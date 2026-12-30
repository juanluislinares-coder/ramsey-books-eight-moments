#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
ulimit -s 60000
export LEAN_PATH="$PWD:$PWD/../Umbral:$PWD/..:$PWD/../Aritmetica:$PWD/../base:${LEAN_PATH:-}"
(cd ..;shasum -a 256 -c --quiet SOURCE.sha256 EXTENSION.sha256; cd Umbral; shasum -a 256 -c --quiet OCHO.sha256)
shasum -a 256 -c --quiet EXTRA.sha256
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom|unsafe)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
for n in Entera Prisma;do
 nice -n 19 lean -j1 -s 65536 -M4600 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -22 "$n.log";exit 1; }
 if grep -E 'warning:|error:|sorryAx|native_decide|Lean.ofReduceBool' "$n.log";then exit 2;fi
 nice -n 19 leanchecker -v "$n" >"relee_$n.log" 2>&1 || { tail -18 "relee_$n.log";exit 3; }
 grep -Fx "replaying $n" "relee_$n.log"
 grep -F 'depends on axioms: ' "$n.log"
done
[[ $(grep -h 'depends on axioms: ' Entera.log Prisma.log | wc -l) -eq 4 ]]
if grep -h 'depends on axioms: ' Entera.log Prisma.log|grep -vE 'depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$';then exit 4;fi
echo 'OK. 2 modules, 2 kernel replays, 4 axiom reports.'
