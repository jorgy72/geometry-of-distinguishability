#!/usr/bin/env bash
# Replay from the six frozen arrays by default. Work in a fresh temporary
# directory so that partial files from earlier runs cannot affect the count.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mode=${1:-frozen}
splits=(0 1)
case $mode in
  frozen|retrain) ;;
  alternate) splits=(2) ;;
  *) echo 'usage: bash replay.sh [frozen|alternate|retrain]' >&2; exit 2 ;;
esac
work=$(mktemp -d)
echo "Replay files in $work"
cd "$work"
g++ -O3 -std=gnu++20 -march=native "$src/screening.cpp" -o screening -lgmpxx -lgmp
for base in 31122600 33122600 35122600; do
  for portion in rest group; do
    name="$portion-$base"
    weights="$src/weights/$name.npz"
    if [[ $mode == retrain ]]; then
      weights="$work/$name.npz"
      if [[ "$portion" == group ]]; then low=0; high=16; else low=16; high=96; fi
      python3 "$src/train.py" $((base+low)) $((base+high)) "$weights"
    fi
    for split in "${splits[@]}"; do
      mkdir -p "split$split"
      out="split$split/$name"
      echo "$out"
      python3 "$src/cases.py" "$weights" "$base" "$split" | ./screening >"$out.discover.csv" 2>"$out.discover.log"
      python3 "$src/cases.py" "$weights" "$base" "$split" "$out.discover.csv" | ./screening verify >"$out.verified.csv" 2>"$out.verified.log"
      diff -u <(cut -d, -f1-4,12- "$out.discover.csv") <(cut -d, -f1-4,12- "$out.verified.csv")
    done
  done
done
python3 "$src/summarize.py" "$mode"
