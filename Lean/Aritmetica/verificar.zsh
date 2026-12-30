#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
ulimit -s 60000
export LEAN_PATH="$PWD:$PWD/..:$PWD/../base:${LEAN_PATH:-}"
(cd ..; shasum -a 256 -c --quiet SOURCE.sha256 EXTENSION.sha256)
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
for n in Salto Exacta Ciclos;do
 nice -n 19 lean -j1 -s 65536 -M5100 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -25 "$n.log";exit 1; }
 if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool|native_decide' "$n.log";then exit 2;fi
 nice -n 19 leanchecker -v "$n" >"relee_$n.log" 2>&1 || { tail -20 "relee_$n.log";exit 3; }
 grep -Fx "replaying $n" "relee_$n.log"
 grep -F 'depends on axioms: ' "$n.log"
done
[[ $(grep -h 'depends on axioms: ' Salto.log Exacta.log Ciclos.log|wc -l) -eq 6 ]]
if grep -h 'depends on axioms: ' Salto.log Exacta.log Ciclos.log|grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]';then exit 4;fi
nice -n 19 lean -j1 Orbitas.lean >Orbitas.log 2>&1 || { cat Orbitas.log;exit 5; }
cat Orbitas.log
grep -Fxq 'triangles=26, quadrangles=78, orbits=6' Orbitas.log
grep -Fxq 'triangles=26, quadrangles=91, orbits=7' Orbitas.log
[[ $(wc -l <Orbitas.log) -eq 4 ]]
echo 'OK 3 additional modules checked and replayed, 6 additional axiom reports, one cycle enumeration.'
