#!/usr/bin/env bash
# SPDX-License-Identifier: BlueOak-1.0.0
# Gather what an embedded khana-rkt needs into one directory: Racket's boot files, its collects
# (compiled), and khana-rkt (compiled by that same Racket, with its store).  The directory can be
# moved anywhere; give it to hosigraph as `racketPathsBundle DIR`, or to libhosi as :khana [:racket DIR].
#
#   khana-rkt/scripts/bundle-racket.sh RACKET_PREFIX OUT_DIR
#
# RACKET_PREFIX is a Racket CS installed under a prefix (./configure --prefix=… && make install),
# the one whose libracketcs.a the program links: the boot files must be that Racket's own.  "/usr"
# takes Ubuntu's racket package.  khana-rkt's store must be built first (cargo build --release in
# khana-rkt/store).
#
#   OUT/boot/{petite,scheme,racket}.boot   OUT/collects/ (compiled, only what khana-rkt loads)   OUT/etc/config.rktd
#   OUT/khana-rkt/khana/*.rkt (compiled)   OUT/khana-rkt/store/target/release/libkhana_store.so
set -euo pipefail

prefix=${1:?usage: $0 RACKET_PREFIX OUT_DIR}
out=${2:?usage: $0 RACKET_PREFIX OUT_DIR}
here=$(cd "$(dirname "$0")/.." && pwd)          # khana-rkt/
prefix=$(cd "$prefix" && pwd)

racket=$prefix/bin/racket
if [ "$prefix" = /usr ]; then
  boot=/usr/lib/racket; collects=/usr/share/racket/collects
else
  boot=$prefix/lib/racket; collects=$prefix/share/racket/collects
fi
[ -x "$racket" ] || { echo "bundle: no $racket" >&2; exit 1; }
for b in petite scheme racket; do
  [ -r "$boot/$b.boot" ] || { echo "bundle: no $boot/$b.boot" >&2; exit 1; }
done
store=$here/store/target/release/libkhana_store.so
[ -r "$store" ] || { echo "bundle: no $store (cargo build --release in khana-rkt/store)" >&2; exit 1; }
[ -e "$out" ] && { echo "bundle: $out is there already" >&2; exit 1; }

# Made beside OUT_DIR and moved there only when whole: OUT_DIR is never a bundle half made.
mkdir -p "$(dirname "$out")"
final=$(cd "$(dirname "$out")" && pwd)/$(basename "$out")
out=$(mktemp -d "$final.partial.XXXXXX")
trap 'rm -rf "$out"' EXIT
chmod 755 "$out"
mkdir -p "$out"/boot "$out"/etc "$out"/khana-rkt/khana "$out"/khana-rkt/store/target/release

cp -p "$boot"/petite.boot "$boot"/scheme.boot "$boot"/racket.boot "$out"/boot/
cp -rp "$collects" "$out"/collects
# Where this Racket keeps the compiled collects: next to them ("same"), or under a root of its own,
# where the tree repeats the collects' absolute path.  Either way they go next to them here.
"$racket" -e '(for ([r (current-compiled-file-roots)] #:unless (eq? r (quote same))) (displayln r))' |
  while IFS= read -r root; do
    tree=$root/${collects#/}
    if [ -d "$tree" ]; then cp -rp "$tree"/. "$out"/collects/; fi   # a root may hold no collects
  done
# Paths in the bundle are its own: no compiled-file roots, nothing absolute.
echo '#hash()' > "$out"/etc/config.rktd

# the sources only: what they compile to is made below, by this Racket
(cd "$here" && find khana -name '*.rkt' -not -path '*/compiled/*') |
  while IFS= read -r f; do mkdir -p "$out/khana-rkt/$(dirname "$f")"; cp -p "$here/$f" "$out/khana-rkt/$f"; done
cp -p "$store" "$out"/khana-rkt/store/target/release/
"$racket" -e "
  (require compiler/cm)
  (parameterize ([current-compiled-file-roots (list 'same)])
    (for ([f (in-directory \"$out/khana-rkt/khana\")]
          #:when (regexp-match? #rx\"[.]rkt$\" (path->string f)))
      (managed-compile-zo f)))"
# Of the collects, only the compiled modules khana-rkt loads, and no sources: Racket loads a .zo whose
# source is not there.  (All of them, with their sources, are some 37 MB; these are some 8.)
"$racket" "$here/scripts/collects-used.rkt" "$collects" "$out"/khana-rkt/khana/*.rkt > "$out/used"
[ -s "$out/used" ] || { echo "bundle: no collects found used" >&2; exit 1; }
mv "$out/collects" "$out/collects.all"
while IFS= read -r f; do
  d=$(dirname "$f"); b=$(basename "$f")
  zo=$d/compiled/${b%.*}_${b##*.}.zo
  [ -r "$out/collects.all/$zo" ] || { echo "bundle: no $zo" >&2; exit 1; }
  mkdir -p "$out/collects/$d/compiled"
  cp -p "$out/collects.all/$zo" "$out/collects/$zo"
done < "$out/used"
rm -rf "$out/collects.all" "$out/used"
# Racket loads a .zo only when it is not older than its source.
find "$out" -name '*.zo' -exec touch {} +

[ -r "$out"/khana-rkt/khana/compiled/embed_rkt.zo ] || { echo "bundle: embed.rkt did not compile" >&2; exit 1; }
mv "$out" "$final"
trap - EXIT
echo "bundled Racket and khana-rkt into $final ($(du -sh "$final" | cut -f1))"
