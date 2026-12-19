#!/bin/sh
# SPDX-License-Identifier: AGPL-3.0-or-later
# spec/sara/ のテスト。cotta(sara の処理系、https://github.com/sara-panna/cotta)を dune build してから:
#   COTTA=path/to/cotta sh spec/sara/run.sh
# 各テストの 1 行目の (* 出力: … *) と、stage0(isara)の出力が同じことを確かめる。
# このディレクトリを hosigraph として SARALIB に置く(use hosigraph.khana; で読める)。
# A COTTA given relative is read from where the script was started; the default, from this directory.
case ${COTTA:-} in
  '') ;;
  /*) ;;
  *) COTTA=$(cd "$COTTA" 2>/dev/null && pwd) || { echo "COTTA がありません"; exit 2; } ;;
esac
cd "$(dirname "$0")" || exit 2
COTTA=${COTTA:-../../../cotta}
ISARA=$COTTA/_build/default/stage0/isara.exe
[ -x "$ISARA" ] || { echo "isara がありません($ISARA)。cotta で dune build してください"; exit 2; }
LIB=$(mktemp -d)
trap 'rm -rf "$LIB"' EXIT
ln -s "$PWD" "$LIB/hosigraph"
export SARALIB=$LIB
ok=0; bad=0
for f in tests/*.sara; do
  name=$(basename "$f" .sara)
  want=$(head -1 "$f" | sed -n 's/^(\* 出力: \(.*\) \*)$/\1/p')
  got=$("$ISARA" "$f" 2>&1)
  if [ "$got" != "$want" ]; then
    bad=$((bad+1)); echo "FAIL $name"; echo "   期待: $want"; echo "   実際: $got"; continue
  fi
  ok=$((ok+1)); echo "ok   $name"
done
echo "$ok passed, $bad failed"
[ "$bad" = 0 ]
