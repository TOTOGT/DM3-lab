#!/bin/bash
# Emergency reclamation of THIS RUN's own storage so the reports can still be written. Last resort; never touches any GitHub artifact or out/ (the archive).
# usage: l9_reclaim.sh <report-file>
# env:   RECL_THRESHOLD   free bytes below which reclamation starts (default 1 GiB)
#        RECL_CRITICAL    free bytes below which UNARCHIVED build progress on the volume may be given up (default 128 MiB)
#        RECL_SAVED       "true" if a verified archive exists in out/        RECL_UPLOADED  "success" if that archive was published
# Order: (1) this run's own swap file, (2) the loop volume, released SAFELY: stop holders, unmount the bind mounts, unmount the volume, detach the loop device, then delete the image.
# A lazy unmount is never used: it leaves the loop device and the image's blocks referenced, so deleting the image would free nothing.
# Free space is measured before and after every step and only the measured difference is reported.
set -u
R="$1"; TH="${RECL_THRESHOLD:-1073741824}"; CRIT="${RECL_CRITICAL:-134217728}"; SAVED="${RECL_SAVED:-false}"; UP="${RECL_UPLOADED:-skipped}"
WS="${GITHUB_WORKSPACE:-$PWD}"; IMG=/l9vol.img; VOL=/l9vol; HERE="$(cd "$(dirname "$0")" && pwd)"
avail() { df -B1 --output=avail / | tail -1 | tr -dc 0-9; }
log() { echo "$*" | tee -a "$R"; }
A0=$(avail)
if [ "$A0" -ge "$TH" ]; then log "reclaim: not needed (root avail $A0 B >= threshold $TH B)"; exit 0; fi
log "reclaim: root avail $A0 B < threshold $TH B; saved=$SAVED upload=$UP"
# (1) own swap
if [ -f /l9swap.img ] || swapon --show=NAME --noheadings 2>/dev/null | grep -qx /l9swap.img; then
  if swapon --show=NAME --noheadings 2>/dev/null | grep -qx /l9swap.img; then sudo swapoff /l9swap.img || log "swapoff FAILED: swap kept"; fi
  if ! swapon --show=NAME --noheadings 2>/dev/null | grep -qx /l9swap.img; then sudo rm -f /l9swap.img; else log "swap file still active: not removed"; fi
fi
A1=$(avail); log "after swap: root avail $A1 B (measured reclaimed $((A1 - A0)) B)"
[ "$A1" -ge "$TH" ] && exit 0
[ -f "$IMG" ] || { log "no loop image to release: nothing more to reclaim (root avail $A1 B)"; exit 0; }
# (2) the loop volume. Is anything on it still the only copy of the work?
if [ "$SAVED" = true ]; then
  if [ "$UP" = success ]; then log "volume release allowed: its content is archived in out/ and the archive is published"
  else log "volume release allowed: its content is archived and verified in out/ (the archive in out/ is UNPUBLISHED and is NOT touched; the volume copy is a duplicate)"; fi
else
  if [ "$A1" -ge "$CRIT" ]; then log "volume NOT released: no verified archive exists, so the volume holds the only copy of the build progress; free space ($A1 B) is above the critical limit ($CRIT B). Reports will be reduced instead."; exit 0; fi
  log "LOSS: no verified archive exists and root free space is critical ($A1 B < $CRIT B): UNARCHIVED build progress on the loop volume is being discarded so that the reports can be written. This is recorded here and in the milestones."
  echo "LOSS" > "$(dirname "$R")/RECLAIM-LOSS.txt"
fi
MOUNTS=$(awk -v ws="$WS/rp-cert/" -v v="$VOL" '$2 ~ "^"ws || $2 == v {print $2}' /proc/mounts | sort -r)
kill_holders() {
  local pids; pids=$(python3 -I "$HERE/l9_cert.py" survivors -1 $MOUNTS "$VOL" 2>/dev/null | awk -F'\t' '{print $1}')
  [ -n "$pids" ] || return 0
  log "stopping processes that hold the volume: $(echo $pids)"; kill -TERM $pids 2>/dev/null; sleep 3; kill -KILL $pids 2>/dev/null; sleep 1
}
FAIL=0
for m in $MOUNTS; do
  if ! sudo umount "$m" 2>>"$R"; then kill_holders; sudo umount "$m" 2>>"$R" || { log "umount $m FAILED (still referenced): space cannot be reclaimed from the volume"; FAIL=1; }; fi
done
if [ "$FAIL" = 0 ] && mountpoint -q "$VOL" 2>/dev/null; then sudo umount "$VOL" 2>>"$R" || { log "umount $VOL FAILED"; FAIL=1; }; fi
if [ "$FAIL" = 0 ]; then
  for d in $(losetup -j "$IMG" 2>/dev/null | cut -d: -f1); do sudo losetup -d "$d" 2>>"$R" || { log "losetup -d $d FAILED"; FAIL=1; }; done
  [ -z "$(losetup -j "$IMG" 2>/dev/null)" ] || { log "loop device still attached to $IMG"; FAIL=1; }
fi
if [ "$FAIL" = 0 ]; then sudo rm -f "$IMG"; sync; log "volume released: mounts removed, loop device detached, image deleted"
else log "volume NOT released (references remain); image kept; no space claimed from it"; fi
A2=$(avail); log "after volume step: root avail $A2 B (measured reclaimed by this step $((A2 - A1)) B; total measured reclaimed $((A2 - A0)) B)"
[ "$A2" -ge "$TH" ] || log "WARNING: root avail $A2 B is still below the threshold $TH B"
exit 0
