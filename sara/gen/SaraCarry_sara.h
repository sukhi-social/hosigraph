#if defined(__STDC_VERSION__) && __STDC_VERSION__ < 202311L
#include <stdbool.h>
#include <stddef.h>
#define nullptr NULL
#define static_assert _Static_assert
#define thread_local _Thread_local
#define alignas _Alignas
#define alignof _Alignof
#endif
/* SaraCarry_sara.h -- sara2c --lib が carry.sara から生成した、SaraCarry_sara.c の公開する関数の宣言 */
#ifndef SARA_SARACARRY_H
#define SARA_SARACARRY_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* どの関数も、0 を返せば成功で、結果を *out に書く。
   1 を返せば実行時エラーで、メッセージ(UTF-8、NUL 終端)を err に err_cap バイトまで書く(512 バイトあれば切れない)。
   どのスレッドからでも同時に呼べる。値は呼び出しの間だけ使い、エラーのときも、その呼び出しで確保したものは全部解放する。

   Int64 は int64_t 1 つ。結果が 64 ビットに収まらなければエラー。
   Int(上限なし)は、引数では (a, a_n, a_limbs) の 3 つ、結果では (*out, *out_n, *out_limbs) の 3 つ。
   桁数 n が 0 なら、値は a(*out)そのもの。0 でなければ、絶対値を |n| 個の 2^32 進の桁(下の桁から)で持ち、
   n が負なら負の数。結果の桁の配列は malloc したもので、呼んだ側が free する(n が 0 なら nullptr)。 */

/* 組やリストを受け渡す関数は、値を int64_t の列に平らに並べる: Int64 は 1 語、組は成分を順に、リストは長さのあとに要素を順に。
   Int は桁数 n の 1 語のあと、n が 0 なら値の 1 語、でなければ 2^32 進の桁を 1 語に 1 つずつ |n| 語。
   in には全部の引数を順に並べる。成功すれば *out に結果の列(malloc)と *out_len を書くので、下の関数で手放す */
void SaraCarry_free(int64_t *p);

/* carryKeep : (Int | Int | Int | Int)_ => Int_ */
int SaraCarry_carryKeep(const int64_t *in, size_t in_len, int64_t **out, size_t *out_len, char *err, size_t err_cap);

/* 試験用: 呼び出しの終わりに残っていた値の数(参照カウントの漏れ)。いつも 0 のはず */
uint64_t SaraCarry_leaks(void);

#ifdef __cplusplus
}
#endif

#endif /* SARA_SARACARRY_H */
