# khana-rkt

> [!NOTE]
> これは、プロセスの中に持つ khana の**前の版**です。hosigraph をふつうにビルドすると、いまは Rust の [khana-rs](../../khana-rs/README.md) が使われます。
> khana-rkt も、cabal の flag `khana-racket` で、引きつづきビルドとテストをしています。

hosigraph の「いま」(khana)のための Datalog エンジンです。Racket で書いてあり、プロセスの中に埋め込めます。
ねらいは SNS の毎日の仕事です。ActivityPub と Matrix で毎回くりかえされる、決まった形の問い(タイムライン、次のページ、IRI での参照、スレッド、部屋のいまの状態)を、数ミリ秒で返します。
English: [README.md](README.md)

クエリは Datomic 系の書き方(`:find` `:in` `:where`、ルール、`pull`、集約)です。

khana-rkt は [Datalevin](https://github.com/datalevin/datalevin) にインスパイアされました。クエリの書き方も、`fulltext` も、ソートされた索引を範囲で読む考え方も、Datalevin から学んだものです。
Datalevin は大好きなプロジェクトです。ぜひ見てみてね。

## 使いかた

Racket 9.3(CI はこの版で回しています。8.10 でも動いていましたが、もう CI では試していません)。

```racket
(require "khana/main.rkt" "khana/vocab/activitypub.rkt" json)

;; JSON で届いたものを、そのまま入れる
(define db (for/fold ([db (empty-db ap-schema)]) ([activity inbox])   ; inbox: string->jsexpr したもの
             (db-with db (ap->tx db activity))))

;; 決まった形の問いは、一度だけ準備する
(define home
  (prepare "[:find ?n ?at :in $ % ?me
             :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/published ?at]
                    (visible ?n ?me)
             :order-by [?at :desc ?n :desc] :limit 20]"))

(home db ap-rules me)          ; => (#(#uuid "01a2…" 1800000000000) …)  新しい順に 20 件
```

次のページは、前のページの最後の行 `[?n ?at]` をカーソルにして、比較で書きます。時刻が同じ行を落とさないように、ID も添えます。

```racket
"[:find ?n ?at :in $ % ?me ?at0 ?n0
  :where … [(<= ?at ?at0)] (not [(= ?at ?at0)] [(>= ?n ?n0)])
  :order-by [?at :desc ?n :desc] :limit 20]"
```

`[(<= ?at ?at0)]` は索引の範囲として読まれます(10 万件で、時刻だけのカーソルと同じ 4 ms)。

## ID は UUIDv7

新しいエンティティには UUIDv7(RFC 9562)が付きます。先頭 48 ビットがミリ秒の時刻なので、ID の順は作られた順です。ノードどうしが相談しなくても重なりません。

* `(empty-db schema)` は UUIDv7。いままでどおりの整数がよければ `(empty-db schema #:ids 'long)`。
* ホストが決めた ID(イベントログが持つ UUID など)は、そのまま受けとります。ちがう種類の ID は断ります。
* クエリの中では `uuid-ms`(作られたミリ秒)、`uuidv7-floor` / `uuidv7-ceiling`(あるミリ秒の最小・最大の ID)が使えます。たとえば「この 1 分で作られたもの」は `[(uuidv7-floor ?since) ?lo] [(>= ?e ?lo)]` です。
* UUID は 128 ビットの数として持ち、ハッシュは作るときに一度だけ計算します。整数 ID とくらべて、書き込みで 1.4 倍、読みでは同じくらいです(下の表)。

## ディスクに置く

「いま」が RAM に収まらなくてもよいように、索引を redb のファイルに置けます。問いの書き方も答えも、メモリのときと同じです。

```racket
(define db (open-db "/var/lib/khana/now.redb" ap-schema))     ; なければ作る。スキーマと ID の種類はファイルが覚える
                                                                 ; 開きなおすときに属性を unique にするなら、同じ値を持つエンティティが二つあれば断る
(define r (transact db tx #:seq 4211))                          ; 一つの redb トランザクション。seq もいっしょに確定する
(define db2 (tx-report-db-after r))
(home db2 ap-rules me)   ; 上で prepare した問い
(db-seq db2)       ; => 4211  開きなおしたら、ここからテールログを重ねる
(db-sync! db2)     ; fsync。ふだんの書き込みは fsync しない(落ちても壊れないが、最後の fsync より後の書き込みは失われうる)
(db-verify db2)    ; 全部のレコードを読んで確かめる
(close-db db2)
(verify-db-file "/var/lib/khana/now.redb")  ; 閉じたファイルを、redb 自身の構造の検査まで含めて確かめる
```

* **索引**:`eav` は `[e][属性][値]`、`ave` は `[属性][値][e]` のキーです。値は `value-compare` と同じ順に並ぶバイト列にしてあるので(`khana/codec.rkt`)、範囲の比較も、`:order-by` で順に読んで止まる道も、そのまま redb の範囲読みになります。属性ごとの件数(プランナが使う)も、同じトランザクションで持ちます。
* **db は値のまま**:db の値は redb の読みスナップショットを持ちます。古い db の値は、後で書かれたものを見ません。書けるのは一番新しい db だけです(ディスクの khana は前にしか進みません)。
* **古い値は手放す**:スナップショットがある間、redb はそれ以降に空いたページを使い回せないので、古い db の値を持っているとファイルが伸びます。閉じるのは GC がたどり着いたときのファイナライザで、ずっと後になることがあります。前の値を使い終わった書き手は `(db-release! old new)` を呼びます(ホスト向けの入口と hosigraph の操作は呼びます)。呼んだあとの `old` は読みません。`KHANA_CACHE_MB` は、ファイルごとの redb のページキャッシュの大きさです(redb の既定は 1 GiB)。
* **メモリに置くもの**:属性の一覧と、読んだものの小さなキャッシュ(エンティティ、値ごとのエンティティ、件数。10 万件を超えたら捨てる)だけです。`transact` は、触ったエンティティだけを読み込んで変え、差分を書きます。
* **ほかの place から読む**:開いた place が `(db-store-address db)` を渡せば、ほかの place は `(db-view n path)` で、同じファイルのいちばん新しいコミットを読めます。書き込みと並んで読めます。`(db-view-newest v)` は、新しいコミットがあれば新しいビューを返します。ビューは書けません。`close-db` はビューのスナップショットだけを閉じます。ファイルを閉じるのは開いた place で、すべてのビューを閉じたあとです。
* **壊れたら**:読みで気づけるのは、中身が変わったレコード(チェックサム)と、順番や範囲を外れたキーです。`exn:khana-store`(`'corrupted`)になります。壊れた枝ページのせいで読み飛ばされたレコードは、読みでは気づけず、答えが欠けるだけです。それに気づくのは、件数と和を表ごとに照らす `db-verify` です。落ちたあとに開いたときなどに呼んでください。開いている db はスナップショットを持つので、`db-verify` が確かめるのはレコードだけです。redb 自身の構造の検査(`check_integrity`)までするには、閉じたファイルに `verify-db-file` を使います。khana はイベントから作り直せばよい、という前提です。

10 万件の投稿で(`racket bench-sns.rkt --disk`、キャッシュに載った状態は 5 回の中央値):

| | メモリ | ディスク | ディスク、開いた直後の 1 回目 |
|---|---|---|---|
| ホーム、新しい 20 件 | 3.9 ms | 4.9 ms | 24 ms |
| ホーム、次のページ | 3.8 ms | 5.0 ms | 29 ms |
| ある人の新しい 20 件 | 0.1 ms | 0.2 ms | 0.3 ms |
| サーバー全体の新しい 20 件 | 0.1 ms | 0.2 ms | 0.2 ms |
| 書き込み(2,000 人、20 万フォロー、10 万投稿) | 4.2 s | 11.8 s | |

「開いた直後」は khana のキャッシュが空の状態で、OS のページキャッシュには載っています。RAM を超えてディスクから読むときの速さは、まだ測っていません。

## ActivityPub と Matrix

`khana/vocab/` に、それぞれのスキーマ、毎回の問いのためのルール、受けとった JSON をトランザクションにする関数があります。

**ActivityPub**(`activitypub.rkt`:`ap-schema` `ap-rules` `ap->tx`)

* 属性は ActivityStreams の名前に `:ap/` を付けたもの(`:ap/attributedTo` `:ap/inReplyTo` `:ap/to` …)。時刻は Unix ミリ秒の数です。
* IRI を持つものは一つのエンティティで、`:ap/id` で引けます。名前だけ出てきた IRI にも、そのぶんのエンティティができるので、本体より先に参照が届いても困りません。
* khana は「いま」なので、アクティビティは「いま」を変えます。Create と Update は入れ、Delete は消し、Undo は取り消されたものを消します。Follow への Accept は、その follow を承認ずみにします。
* ルール:`(public ?o)`、`(follows ?a ?b)`、`(follow-requested ?a ?b)`、`(visible ?o ?viewer)`(公開、自分のもの、宛先、フォロワー限定でフォローしている)、`(in-thread ?root ?x)`、`(reply-to ?r ?p)`、`(liked ?o ?who)`、`(boosted ?o ?who)`、`(mentions ?o ?actor)`。
* `:ap/attributedTo+published` を持つので、ある人の投稿を新しい順に読むときは、その人のぶんだけ索引を読みます。

**Matrix**(`matrix.rkt`:`matrix-schema` `matrix-rules` `matrix->tx`)

* イベントは `:m/event-id`、部屋は `:m/room-id`、ユーザーは `:m/user-id` で引けます。
* `:m/room+ts` を持つので、「この部屋の新しい 50 件」はその部屋の索引を後ろから読むだけで、`from` トークンは最後のイベントの `(ts, エンティティ ID)` で、上のタイムラインと同じ形です。
* ルール:`(state ?room ?type ?key ?ev)`、`(member ?room ?user ?membership)`、`(joined ?room ?user)`、`(room-name ?room ?n)`、`(room-topic ?room ?t)`、`(message ?room ?ev)`、`(reaction ?target ?key ?sender)`、`(in-thread ?root ?ev)`、`(reply-to ?ev ?parent)`。
* redaction は、消された中身を「いま」から外します(全文検索からも)。
* **いまの状態**は「(type, state key) ごとに、origin_server_ts が一番新しい状態イベント(同じならエンティティ ID が大きいほう)」です。一つのサーバーが順に見た状態であって、サーバーをまたぐ Matrix の state resolution(イベントのグラフが要る)ではありません。

**関数**:`iri-host`(IRI のホスト、小文字)、`mxid-server` / `mxid-localpart`(`@alice:example.org` の部分)、`starts-with?` `ends-with?` `includes?`、ほか(下の「できること」)。
**集約**:`(argmax ?key ?x)` / `(argmin ?key ?x)` は、`?key` が一番大きい(小さい)行の `?x` です。「最後に更新したもの」「一番古いメンバー」のような問いに使います。

## 決まった形の問いを速く

* **`prepare`**:クエリを一度だけ読み、関数にして返します。`q` も、同じクエリの読みとり結果は覚えておきます。
* **順に読んで止まる**:`:order-by [?at :desc …] :limit n` で、`?at` があるパターン `[?n :attr ?at]` の値なら、その属性のソートされた索引を新しい順に読みます。残りの句を少しずつまとめて当て、`offset + limit` 行がそろい、順番の値がそこを過ぎたら止まります。
  まとめる量は、それまでの当たりの割合から決めます。条件がめったに当たらず読む量がふくらんだら、あきらめてふつうの評価にもどります。
  スキーマに `[:k :attr]` のタプルがあり、`:k` が `:in` で与えられていれば(部屋、投稿者)、キーごとにタプルの索引を読みます。
* **比較は範囲に**:`<` `>` `<=` `>=`(定数か `:in` の値とくらべるもの)と `starts-with?`(IRI の前方一致、たとえば `"https://khana.example/"`)は、ソートされた索引の範囲になります。

2,000 人(それぞれ 100 人をフォロー)、10 万件の投稿で、`racket bench-sns.rkt`(5 回の中央値。右は、同じ問いを順に読む道を使わずに答えたとき):

| | 時間 | ふつうの評価 |
|---|---|---|
| ホーム、新しい 20 件 | 4.6 ms | 52 ms |
| ホーム、次のページ | 6.2 ms | 58 ms |
| ある人の新しい 20 件 | 0.2 ms | 0.6 ms |
| サーバー全体の新しい 20 件 | 0.1 ms | 773 ms |

## 埋め込む

`khana/embed.rkt` が、ホスト向けの入口です。UTF-8 の EDN を bytes で受けて bytes で返し、答えは `[:ok 値]` か `[:error "…"]` です(例外は外へ出しません)。

```
khana-open        schema-edn ids        ; メモリに。"activitypub" / "matrix" でその語彙
khana-open-file   path schema-edn ids readers   ; ディスク(redb)に。schema と ids は空ならファイルが覚えているもの
khana-transact    handle tx-edn         ; => [:ok {tempid id …}]
khana-query       handle query-edn args-edn   ; args の %activitypub / %matrix はそのルール
khana-query-async handle query-edn args-edn reply tag   ; => [:ok tag]。答えはあとで reply に
khana-close       handle                ; 読み手がビューを手放してから閉じる
khana-op          handle request-edn    ; hosigraph の khana がする操作(下)
khana-op-async    handle request-edn reply tag   ; その読みを読み手に。=> [:ok tag]、答えはあとで reply に
```

**hosigraph の khana として。** `khana-op` は、hosigraph の khana がする操作を一つずつ受けます。`{:op :entity :e 7}`、`{:op :page :lo 7 :n 100}`、`{:op :highest :a :at :cur [v e] :n 20}`、`{:op :transact :ops [[:db/add …] …]}` などで、一覧は `khana/hosi.rkt` の頭にあります。

* Datalevin の khana が Clojure でしていることを、ここでします。答えの形は、hosigraph がそちらから読む形と同じです。
* 一意の値の衝突は、Datalevin と同じ言い方で断ります。hosigraph はその文から属性と持ち主を読みます。
* EDN で書けないキーワード(IRI など)は、入りは `#hosi/kw "…"`、出は `(hosi/kw "…")` です。ルールは `#hosi/rules "[…]"` で入ります。

hosigraph の `KhanaRacket` が、これをプロセスの中から使います(`docs/guide/khana.md` の「khana-rkt inside the process」)。

**どのスレッドからでも呼ぶ。** `embed/khana_host.c` は、Racket を専用のスレッドで起動して、ほかのどのスレッドからの呼び出しも、そのスレッドに渡して答えを待ちます。

* 呼び出しは一つずつ、来た順に走ります。呼び出しは列に並び、Racket のスレッドは並んでいるものを続けて片付けます(呼び手が一人ずつ起きるのを待ちません)。
* 眠っているスレッドを起こすのは、軽い呼び出しそのものより高くつきます(小さな VM で 20 µs ほど)。それで、Racket のスレッドは次の呼び出しを、待っている呼び手のうち一人は答えを、眠る前に 50 µs ほど回って待ちます。回るのを一人に限るのは、全部のコアで回ると Racket のスレッドと読み手の取り分がなくなるからです。
* 待っている間、そのスレッドは deactivate しておくので、読み手の place は GC できます。
* 8 スレッドから同時に、それぞれ別のファイルに書いて読むテストが `make -C embed host-test` です。1・4・8 スレッドから呼んで、一秒あたりの数と待ち時間(中央値、99%、99.9%、最長)を測るのが `make -C embed host-bench` です。

**スレッド。** Racket は、起動した OS スレッド一本から呼びます。書き込みと `khana-query` はそこで走ります。書き込みはハンドルごとに一つずつで、`khana-query` は書き込みを待たずに、いちばん新しい db の値を読みます。

ディスクの khana は、読み手の place にも読ませられます。読み手はそれぞれが自分の OS スレッドを持ちます。

* 読み手は、プロセスに一つのプールで、どの khana も共有します。place は一つ約 60 MB、起こすのに 0.1〜0.2 秒かかるので、khana ごとには持ちません。
* `khana-open-file` の最後の引数は、その khana が読み手をいくつ使いたいかです。0 なら非同期には読みません。プールは、これまでに求められたいちばん大きい数まで増えます。
* 読み手は、非同期の問いが初めて来たときに起こします(開いたときではありません)。
* 各読み手は、読んだ khana ごとにビューを持ちます。`khana-close` は、それより前に渡した頼みに全部答えさせてから、その khana に「閉じた」と印を付け、全部の読み手がビューを手放したのを待って、ファイルを閉じます。
* Racket CS の GC は、全部の place を一度に止めます。大きい GC は、どの place のヒープも見て回ります。その大半は、プロセスが終わるまで生きるコードとモジュールです(開いた側で約 60 MB、読み手一つで約 12 MB)。それで、プールが増えて読み手が読み込みを終えたところで、生きているものを Chez Scheme の static 世代に移します。大きい GC は約 45 ms から数 ms になり、C のホストから 4 つの読み手で 12 万回読んだときのいちばん長い待ちは、25〜65 ms から 8〜19 ms になりました。そのとき生きているほかのものも移って解放されなくなるので、プールが増えるとき(一つのプロセスで数回まで)だけにしています。

* `khana-query-async`(問い)と `khana-op-async`(`khana-op` の読み。書き込みは断ります)は、頼みを読み手に渡して、すぐ戻ります。
* 読み手は、問いを受けた時点でいちばん新しいコミットを、互いに並んで、書き込みとも並んで読みます。同じ redb のストアを、番地を渡して共有しています(`db-view`)。
* 答えは C の関数 `void reply(int64_t tag, const uint8_t *bytes, size_t len)` に、読み手のスレッドの上で届きます。`reply` はその番地(数)で渡します。bytes は呼ばれている間だけ有効なので、写してすぐ戻ってください。
* `reply` は、読み手たちがそれぞれのスレッドから、同時に呼ぶことがあります。どのスレッドから同時に呼ばれても安全に作ってください。`reply` の中から Racket を呼んではいけません(Racket を起動したスレッドではないからです)。
* `khana-query-async` を使うホストは、Racket を呼んでいない間、起動したスレッドを `Sdeactivate_thread()` しておきます(次に呼ぶ前に `Sactivate_thread()`)。動いているのに Racket を走らせていないスレッドがあると、ほかの place は次の GC でそこを待って止まります。`embed/embed-demo.c` がその形です。

2 万人のディスクの khana に 400 問(年齢の幅と町で数える)を聞いたときは、次のとおりでした(4 コア、`racket bench-embed.rkt`)。

| | 400 問 |
|---|---|
| 一つずつ(`khana-query`) | 2308 ms |
| 読み手 1 | 2495 ms |
| 読み手 2 | 1434 ms |
| 読み手 4 | 1013 ms |

C から、読み手 4 つに軽い問いを 1 万回渡したときは、1 問あたり 47 µs でした(`make -C embed run`)。

**Racket 9 の並列スレッド(試し)。** `racket bench-parallel.rkt PEOPLE QUESTIONS range|short` は、同じ問いを読み手の place と、同じ place の並列スレッド(`thread #:pool`。ヒープを共有するので、頼みも答えも写しません)に答えさせて比べます(Racket 9.0 以上。答えは一つずつ確かめます)。2 万人、4 コア、Racket 9.3 で:

| | 1 | 2 | 4 | 8 |
|---|---|---|---|---|
| 軽い問い(handle で一人)、place | 95〜100 µs | 49〜51 µs | 35〜37 µs | 42〜43 µs |
| 軽い問い、並列スレッド | 44〜56 µs | 28〜29 µs | 14〜15 µs | 14〜16 µs |
| 重い問い(数える、約 4 ms)、place | 4.3〜4.8 ms | 2.4〜2.5 ms | 1.3〜1.6 ms | 1.6〜1.7 ms |
| 重い問い、並列スレッド | 4.5〜4.7 ms | 2.5〜2.6 ms | 1.4〜1.5 ms | 1.4〜1.6 ms |

(1 問あたり。一つずつ順に聞くと、軽い問いは 53〜55 µs。)軽い問いでは写す手間がなくなる分、並列スレッドが 4 つで約 2.4 倍速く、重い問いでは同じです。

並列スレッドは、変更できるハッシュ表をロックで守ります。問いを読んだ形を取っておく表(`engine.rkt` の `parsed-cache`)と、表の名前の表(`redb.rkt`)がそれで、4 コアで 4 つの並列スレッドが軽い問いを投げると、そのロックの順番待ちで 1 問 90〜300 µs になりました。二つとも、箱に入れた変更できないハッシュ(読むのにロックは要らず、`box-cas!` で丸ごと替える)にしてあります。規則の表(`rules-cache`、規則を渡す問いだけが使う)は、まだロックのある表です。読み手を並列スレッドに替えるのは、まだしていません(#58)。

`embed/` に、Racket CS(`libracketcs`)を C のプログラムに入れて、これを呼ぶ例があります(`make -C embed run`)。Linux では、Ubuntu の `racket` のパスか、`RACKET_PREFIX=…` でソースから作った Racket(`scripts/build-pic-racket.sh`)のパスを使います。CI は後者で 9.3 を使っています(racket-lang.org の Linux 版には `libracketcs.a` がありません)。
1 回の問いは、C から呼んで **56〜74 µs** でした(2 回測って)。いまの JVM の khana へのパイプの往復は約 100 µs、`dtlv` は 2〜6 ms です。
Haskell からは、`embed/khana_host.c` の関数を FFI で呼びます(hosigraph の `KhanaRacket` がそうしています)。
C から持つ Racket の値は、GC で動くので `Slock_object` で止めておきます(例の `keep`)。

**macOS と Windows。** khana-rkt そのもの(テストと 120 問)は、Linux・macOS・Windows の CI で回っています。ストアは cargo が作る名前で読みます(Windows では `khana_store.dll`)。
`embed/` の C のホストは、Linux と macOS では POSIX のスレッド、Windows では Win32(SRW ロックと条件変数)で動きます。Windows では GCC か Clang で作ります(`__atomic` を使うので)。
macOS と Windows では、racket-lang.org の Racket CS に動的にリンクします。`make -C embed host-test RACKET_HOME=…` の `RACKET_HOME` は、`collects` のある一番上のディレクトリです。空白のないパスにしてください(macOS ならシンボリックリンク、Windows なら `cygpath -m -s` の短い名前)。

* macOS:`lib/Racket.framework/Versions/<版>/Racket` をパスで指してリンクします(このフレームワークには `Versions/Current` がないので、`-framework Racket` では見つかりません)。このライブラリは自分を相対パスで名乗っていて dyld が探さないので、リンクしたプログラムの中でその名を `@rpath/…` に書き換えて、署名し直します。ブートファイルもフレームワークの中にあります。
* Windows:`scripts/racket-link-lib.sh` が作る `lib/libracketcs_*.dll` のインポートライブラリでリンクして、DLL をプログラムの隣にコピーします。ブートファイルは `lib/` にあります。
* Haskell(`-f khana-racket`)からは、`scripts/racket-link-lib.sh RACKET_HOME OUT` が `-lracketcs` で引けるライブラリを `OUT` に作ります。macOS では `@rpath/libracketcs.dylib` と名乗るライブラリのコピー、Windows では Racket が添えている `.def` から作るインポートライブラリです。手順は `docs/guide/khana.md` にあります。
* Racket は、マシンと同じアーキテクチャのものを入れます。Apple Silicon で x86_64 の Racket を使うと Rosetta で動き、arm64 のストアを読めません。

**arm64。** Linux arm64 と macOS arm64 でも CI が回っています。Linux では x64 も arm64 も、ソースから作った Racket 9.3 を使います。Windows arm64 は CI にありません。racket-lang.org の arm64 版(8.14 から)が GitHub の Windows arm64 ランナーで起動しないためです。

**持ち運べる形。** `scripts/` の二つで、Racket ごと一つのディレクトリにまとめます。

* `scripts/build-pic-racket.sh PREFIX`:Racket CS(既定で 9.3)をソースから `-fPIC` で作ります。その `libracketcs.a` は共有ライブラリに入れられます。
* `scripts/bundle-racket.sh PREFIX DIR`:その Racket のブートファイルと collects、同じ Racket でコンパイルした khana-rkt、ストアを `DIR` に集めます(Linux で約 22 MB)。collects は khana-rkt が読み込むモジュールのコンパイル済みのものだけを入れ(`scripts/collects-used.rkt` で調べます)、ソースは入れません。ブートファイルは `build-pic-racket.sh` が圧縮します。中に絶対パスはないので、どこに動かしても使えます。

hosigraph の libhosi は、`:khana [:racket DIR]` でこれを使います(`docs/guide/khana.md` の「In libhosi」)。

## どう動くか

データの置き方(DOD)を先に決めて、そこから組んでいます。

* **索引**:datom を `e → a → v` と `a → v → e` の不変ハッシュに入れます(「この値ちょうど」)。さらに属性ごとに、`[v e]` を値の順に並べた二本の平たい配列(ソートされた AVE)を、はじめて範囲や順番を聞かれたときに作ります。書き込みは小さな差分に入り、配列の 1/8 を超えたら読むときに畳みます。古い配列は変えないので、db は値のままです。
* **関係は列と行**:途中の結果は、変数の並びひとつと平たいベクタの行です。句は、どの列を読むかを先に一度だけ決めてから、行を回します。`not` `or` ルール呼び出しは、結合する値の組(重複なし)ごとに一度だけ走らせ、ハッシュで元の行と結びます。
* **プランナ**:句を書いた順には走らせず、毎回いちばん安いものを選びます(述語と `not` は走れるようになったらすぐ。見積もりは索引から。範囲の件数は正確に数えます)。もう誰も使わない変数は、句のたびに行から落とします。`explain-plan` で、選んだ順と行数が見られます。
* **ルール**:呼ばれ方ごとの表を作り、上から評価して、表が育たなくなるまで繰り返します。呼び出しが自分に出会わなければ一回りで終わります。`not` の中のルールは、そこで独立に不動点まで回します(層に分けられる否定)。

20,000 人(友だち 3 人ずつ)、20,000 のノート、20,000 節の木で、`racket bench.rkt`(UUIDv7、5 回の中央値。カッコは `#:ids 'long`):

| | |
|---|---|
| 60,000 エンティティの transact | 1.4 秒(1.0 秒) |
| 一点の lookup、二歩の join | 1 ms 未満 |
| 絞り込み + join | 1.9 ms(1.6 ms) |
| 範囲 `[(>= ?a 98)]` | 0.4 ms |
| 範囲 + join | 1.2 ms(1.0 ms) |
| 年齢でのグループ化(20,000 行) | 30 ms(23 ms) |
| 大きな join(範囲 → 友だち → 範囲) | 21 ms(17 ms) |
| `not` | 1.7 ms(1.2 ms) |
| 新しい順に 20 件(20,000 件から) | 0.1 ms |
| 200 人の、新しい順に 20 件 | 1.3 ms |
| 再帰ルールで部分木(5,460 節) | 213 ms(193 ms) |

## できること

| | |
|---|---|
| `:find` | 変数、`.`、`[?x ...]`、`[?x ?y]`、`:keys` `:syms` `:strs`、`:with` |
| 集約 | `count` `count-distinct` `sum` `avg` `min` `max` `(min n ?x)` `(max n ?x)` `argmin` `argmax` `distinct` `median` `variance` `stddev` `rand` `sample` `(aggregate ?f ?x)`、それに自分の関数 |
| `pull` | 属性、`*`、`:db/id`、入れ子、`...` と深さの数での再帰、逆向き `:ns/_attr`、`:limit` `:default` `:as`、パターンを `:in` から渡す |
| `:in` | `$` と `$名前`(タプルの集まりもソースにできる)、`%`(ルール。データでも文字列でも)、`?x`、`[?x ...]`、`[?a ?b]`、`[[?a ?b]]` |
| `:where` | データパターン(lookup ref も)、述語 `[(f ...)]`、関数 `[(f ...) 束縛]`、`not` `not-join` `or` `or-join`(`[[?必須] ...]` も)`and`、ルール(再帰あり) |
| 関数 | 比較・算術、`str` `subs` `get-else` `get-some` `missing?` `ground` `tuple` `untuple` `identity` `re-find` `re-matches` `like` `in` `not-in`、`clojure.string/*` と `starts-with?` `ends-with?` `includes?` `lower-case`、`iri-host` `mxid-server` `mxid-localpart`、`uuid-ms` `uuidv7-floor` `uuidv7-ceiling`。`current-query-functions` で足せて、`:in` で関数を渡してもよい |
| `fulltext` | `[(fulltext $ :attr ?q {:top n}) [[?e ?a ?v]]]`、`(fulltext $ ?q)`。`:db/fulltext true` の属性(属性を指すなら `:db.fulltext/autoDomain true` も)。BM25 で並べます |
| ほか | `:order-by [?a :desc ?e]` `:limit` `:offset` `:timeout`(ミリ秒)、マップ形式のクエリ |

書き込みは `transact` と `db-with` です。エンティティのマップ、`:db/add` `:db/retract` `:db/retractEntity`、tempid(負の数・文字列)、`:db.unique/identity` での upsert、`:db.unique/value` の検査、lookup ref、ネストしたマップ、逆向きの属性、`:db/isComponent`、合成タプル(`:db/tupleAttrs`)が使えます。

## テスト

```sh
raco test tests/              # エンジン(transact、範囲、順に読む道、UUIDv7 …)と、ActivityPub・Matrix の語彙
racket conformance/run.rkt    # クエリ言語の意味:120 の問いと、決めてある答え
racket conformance/run.rkt --disk   # 同じ 120 問を、ディスクに置いた db で
racket bench.rkt              # 上の表
racket bench-sns.rkt          # タイムラインの表(--disk でディスクに置いて)
racket bench-vs-datalevin.rkt PATH/dtlv   # 同じデータと同じ問いを、Datalevin の dtlv repl でも
make -C embed run             # C に埋め込んで呼ぶ(ディスクと読み手も)
make -C embed host-test       # 専用スレッドの Racket を、8 スレッドから呼ぶ
make -C embed host-bench      # 同じく 1・4・8 スレッドから:一秒あたりの数と待ち時間
racket bench-embed.rkt        # 埋め込みの入口で、一つずつと、読み手 1・2・4 で
```

`conformance/expected.edn` の答えは、2026-12-01 に Datalevin(`dtlv` 1.2.11)から取ったものです。khana の Datalog が同じ意味になるように取って、そのまま khana の基準にしています。問いを足したら、確かめたうえで答えを手で書き足します。
わざと違えたところは一つです。ルール呼び出しの `_` は、パターンと同じく「なんでも」です(`rule/blank-arg`)。

## まだないもの

* **hosigraph とのつなぎのまわり**:hosigraph の `KhanaRacket` で、プロセスの中の khana として動きます(全バックエンド共通のテスト 67 件が通ります)。まだないのは、次のところです。
  * `fulltext` はまだ受けません。
  * 問いとスキャンは読み手が読みます。書き込みと、一点の読み(エンティティ、lookup など)は、Racket のスレッドで一つずつです(`docs/guide/khana.md` の「How it runs」と「Speed」)。
  * libhosi(C ABI)には、`-fPIC` で作った Racket となら入ります(`:khana [:racket DIR]`。上の「持ち運べる形」)。Ubuntu の `libracketcs.a` は位置独立でないので入りません。Linux(x86_64)でしか試していません。
* **ディスクの上で**:古い db の値から枝分かれして書くこと(メモリの `db-with` のような「仮に足してみる」)はできません。書き込みはメモリの約 3 倍かかります。RAM を超える大きさでは測っていません。
* **埋め込みの入口で**:`khana-transact` に seq と durable を渡す口、`db-sync!` と検査の口はまだありません。読み手は 4 つで約 2.3 倍で、コア数どおりには伸びていません。GC を測ると、C のホストからの読みでは時間の 2% ほどで、主な原因ではありませんでした。短い読みでは、頼みと答えの受け渡し(place の間の写しと、眠っているスレッドを起こす待ち)がほとんどです。
* **Matrix の state resolution**:上に書いたとおり、時刻での近似です。
* **全文検索**:BM25 で、ストップワードや語幹の処理、日本語・韓国語の分かち書きはありません(hosigraph の tokenizer をつなぐ予定の場所です)。
* **プランナ**:貪欲に一つずつ選ぶだけです。AEV(エンティティ順の索引)とマージ join もありません。
* **密でサイクルの多いグラフでの右再帰**:呼ばれ方ごとの表が「節の数 × 届く数」に育ち、メモリが二乗で増えます。
* 型(`:db/valueType`)は `ref` と `tuple` のほかは見ていません。`:db/ident`、`as-of`、`entity` API はありません。

## なか

| ファイル | |
|---|---|
| `khana/edn.rkt` | EDN の読み書き(`#:ns{…}` も)、値の全順序、UUID |
| `khana/id.rkt` | UUIDv7 を作る、時刻を読む |
| `khana/store.rkt` | 索引、スキーマ、`transact`、全文検索。メモリとディスクの両方 |
| `khana/sorted.rkt` | ソートされた AVE(平たい配列と差分)、メモリの db のため |
| `khana/disk.rkt` | ディスクの db:スナップショットから読む、キャッシュ |
| `khana/codec.rkt` | 値を、順番を保ったバイト列に |
| `khana/parse.rkt` | クエリとルールを EDN から読みとる |
| `khana/engine.rkt` | 関係(列と行)、プランナ、範囲、順に読む道、ルールの表、集約、`prepare` |
| `khana/builtins.rkt` | クエリから呼べる関数 |
| `khana/pull.rkt` | `pull` |
| `khana/vocab/activitypub.rkt` | ActivityPub のスキーマ、ルール、JSON から |
| `khana/vocab/matrix.rkt` | Matrix のスキーマ、ルール、JSON から |
| `khana/embed.rkt` | 埋め込むホストのための入口 |
| `khana/embed-reader.rkt` | 読み手の place(プロセスに一つのプール):khana ごとにストアのビューを持って、問いと読みに答える |
| `khana/embed-wire.rkt` | 入口と読み手が同じに話すこと(`[:ok …]` / `[:error …]`、引数の読み方) |
| `khana/redb.rkt` | redb の層を Racket から(書き込み、スナップショット) |
| `store/` | redb を包む Rust の層:読むたびのチェックサム、順番と範囲の確認、表ごとの要約、panic を捕まえる |
| `storage-eval/` | LMDB 1.0、libmdbx、redb、独自 mmap をくらべた記録 |
| `khana/main.rkt` | 外に見せるもの |
| `embed/` | C に埋め込む例と、Racket を専用のスレッドで動かす `khana_host.c`、そのテスト(`host-test.c`)と測り(`host-bench.c`) |
| `khana/hosi.rkt` | hosigraph の khana がする操作(`khana-op`) |
| `scripts/` | `-fPIC` の Racket を作る、Racket と khana-rkt を一つのディレクトリにまとめる |
