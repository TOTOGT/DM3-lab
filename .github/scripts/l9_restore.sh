#!/usr/bin/env bash
# Measure-first restore of the certified L9 checkpoint. Never starts extraction unless it provably fits.
# usage: l9_restore.sh <ckpt_dir> <work_dir> <alt_mount|-> [summary_file]
# exit 0 = restored; exit 3 = BLOCKED_DISK (nothing extracted, numbers printed); other = tool failure.
set -euo pipefail
CK=$1; WD=$2; ALT=${3:--}; SUM=${4:-/dev/null}
MARGIN_KB=${L9_MARGIN_KB:-4194304}                       # 4 GiB slack
avail() { df -k --output=avail "$1" | tail -1 | tr -dc 0-9; }
shopt -s nullglob; parts=("$CK"/ckpt.tar.zst.part-*); shopt -u nullglob
[ "${#parts[@]}" -gt 0 ] || { echo "no checkpoint parts in $CK"; exit 4; }
PARTS_KB=$(du -sk "${parts[@]}" | awk '{s+=$1} END{print s}')
AR=$(avail "$WD")
M=$(mktemp)
# measure the decompressed tar (listing only: no disk writes). size = file bytes rounded up to 4 KiB blocks
cat "${parts[@]}" | zstd -d -c | tar -tvf - | awk '
  { t=$1; sz=$3+0; p=$6; if (substr(t,1,1)=="-") { b=int((sz+4095)/4096)*4096; tot+=b; k="other";
      if (match(p,/^rp-cert\/\.lake\/packages\/[^\/]+\//)) k=substr(p,RSTART,RLENGTH); pk[k]+=b } }
  END { printf "TOTAL\t%d\n", tot/1024; for (k in pk) printf "PKG\t%s\t%d\n", k, pk[k]/1024 }' > "$M"
NEED=$(awk -F'\t' '$1=="TOTAL"{print $2}' "$M")
{
  echo "### L9 checkpoint restore plan"
  echo "- compressed parts: $((PARTS_KB/1024)) MiB; extracted (block-rounded): $((NEED/1024)) MiB"
  echo "- free on work disk before extraction: $((AR/1024)) MiB; margin: $((MARGIN_KB/1024)) MiB"
  awk -F'\t' '$1=="PKG"{printf "- %s : %d MiB\n",$2,$3/1024}' "$M" | sort -t: -k2 -n -r
} | tee -a "$SUM"
TAROPT=""
# peak usage is at the end: extracted + 0 remaining parts, so the condition is  NEED + MARGIN <= AR + PARTS
if [ $((NEED + MARGIN_KB)) -le $((AR + PARTS_KB)) ]; then
  echo "- plan A: extract in place" | tee -a "$SUM"
else
  BIG=$(awk -F"\t" '$1=="PKG" && $2 ~ /^rp-cert\//{print $3"\t"$2}' "$M" | sort -n -r | head -1)
  BIGKB=${BIG%%$'\t'*}; BIGP=${BIG#*$'\t'}
  if [ "$ALT" != "-" ] && [ -d "$ALT" ] && [ -n "$BIGP" ] && \
     [ "$BIGKB" -le $(( $(avail "$ALT") - MARGIN_KB )) ] && [ $((NEED - BIGKB + MARGIN_KB)) -le $((AR + PARTS_KB)) ]; then
    PKGDIR="$WD/${BIGP%/}"; STAGE="$ALT/l9-reloc/stage"; RELOC="$ALT/l9-reloc/$(basename "$PKGDIR")-lake"
    [ ! -e "$PKGDIR/.lake" ] || { echo "refusing: $PKGDIR/.lake already exists"; exit 5; }
    rm -f "$STAGE.rc"; mkdir -p "$STAGE"; RELOCPAT="${BIGP}.lake"
    echo "- plan B: ${BIGP%/}/.lake ($((BIGKB/1024)) MiB) relocated to $ALT; alt free $(( $(avail "$ALT")/1024 )) MiB" | tee -a "$SUM"
  else
    echo "- BLOCKED_DISK: need $((NEED/1024)) MiB (+$((MARGIN_KB/1024)) margin) but only $(((AR+PARTS_KB)/1024)) MiB usable; alt mount free: $( [ "$ALT" != "-" ] && echo $(( $(avail "$ALT")/1024 )) || echo none ) MiB. Nothing was extracted." | tee -a "$SUM"
    rm -f "$M"; exit 3
  fi
fi
rm -f "$M"
if [ -n "${RELOCPAT:-}" ]; then
  for p in "${parts[@]}"; do cat "$p"; rm -f "$p"; done | zstd -d -T0 | tee >(set +e; tar -x -C "$STAGE" "$RELOCPAT"; echo $? > "$STAGE.rc") | tar -x -C "$WD" --exclude="$RELOCPAT"
  for _ in $(seq 1 600); do [ -f "$STAGE.rc" ] && break; sleep 1; done
  [ "$(cat "$STAGE.rc" 2>/dev/null || echo 99)" = 0 ] || { echo "relocated-subtree extraction failed"; exit 6; }
  [ -d "$STAGE/$RELOCPAT" ] || { echo "relocated subtree missing after extraction"; exit 6; }
  mkdir -p "$PKGDIR"; mv "$STAGE/$RELOCPAT" "$RELOC"; ln -s "$RELOC" "$PKGDIR/.lake"
else
  for p in "${parts[@]}"; do cat "$p"; rm -f "$p"; done | zstd -d -T0 | tar -x -C "$WD"
fi
df -h "$WD" | tail -1 | tee -a "$SUM"
