#!/bin/sh
# Damage a built database in one place at a time, then read every key in a fresh process.
#   corrupt.sh ENGINE-BINARY DATAFILE-NAME [sum]
# 30 copies, each with 32 random bytes written at a random place in the file
# (half in the middle of a 4 KiB page, half near its end, where the keys of a
# leaf page are).  Each full read is compared with the undamaged one:
#   error    the library said so            crash    the process died
#   harmless the same keys came back        SILENT   other keys came back, no error
set -u
bin=$1; name=$2; sum=${3:-}
work=${WORK:-${TMPDIR:-/tmp}/kv-corrupt}
rm -rf "$work"; mkdir -p "$work/base"
"$bin" build "$work/base" $sum > /dev/null 2>&1 || { echo "build failed"; exit 1; }
base_out=$("$bin" scan "$work/base" $sum 2>/dev/null) || { echo "the undamaged scan failed"; exit 1; }
case "$base_out" in
  *"read to the end; digest "?*) good=$(printf '%s\n' "$base_out" | sed 's/.*digest //') ;;
  *) echo "the undamaged scan did not read to the end: $base_out"; exit 1 ;;
esac
size=$(stat -c %s "$work/base/$name")
pages=$((size / 4096))
error=0; crash=0; harmless=0; silent=0
i=0
while [ $i -lt 30 ]; do
  d="$work/c"; rm -rf "$d"; cp -r "$work/base" "$d"
  page=$(( ($(od -An -N4 -tu4 /dev/urandom) % (pages - 4)) + 2 ))
  if [ $((i % 2)) -eq 0 ]; then inpage=2000; else inpage=4040; fi
  head -c 32 /dev/urandom | dd of="$d/$name" bs=1 seek=$((page * 4096 + inpage)) conv=notrunc status=none
  out=$("$bin" scan "$d" $sum 2>/dev/null); rc=$?
  if [ $rc -ge 128 ]; then crash=$((crash + 1))
  elif echo "$out" | grep -q "read to the end; digest $good"; then harmless=$((harmless + 1))
  elif echo "$out" | grep -q "read to the end"; then silent=$((silent + 1)); echo "  SILENT at page $page+$inpage: $out"
  else error=$((error + 1)); fi
  i=$((i + 1))
done
echo "  30 damaged copies: error $error, crash $crash, harmless $harmless, SILENT $silent"
