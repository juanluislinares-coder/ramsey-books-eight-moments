#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
ulimit -s 60000
[[ -f Clasifica.olean ]]
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)|Lean.ofReduceBool' Modelo.lean;then exit 1;fi
nice -n 19 lean -s 65536 -j1 -M5100 -o Modelo.olean Modelo.lean >Modelo.log 2>&1 || { tail -50 Modelo.log;exit 1; }
if grep -En 'sorryAx|error:|warning:|native_decide|Lean.ofReduceBool' Modelo.log;then exit 2;fi
nice -n 19 leanchecker -v Modelo >relectura_Modelo.log 2>&1
grep -Fx 'replaying Modelo' relectura_Modelo.log
for t in libre isoModelo criterio separacionDirecta;do
 grep -Fx "'Libro.Gemelos.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Modelo.log
done
