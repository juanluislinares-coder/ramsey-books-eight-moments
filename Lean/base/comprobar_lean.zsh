#!/bin/zsh
# Requiere Lean 4.29.1 con Mathlib v4.29.1 en LEAN_PATH.
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
ulimit -s 60000
shasum -a 256 -c --quiet LEAN.sha256
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version | tee version.log
grep -q 'version 4.29.1,' version.log
for n in BaseLibros Vecindad Generador Energia Cuarticas PrimerMomento Bloques EspectroGeneral NoIsos LibrosGeneral FamiliaTotal UnicidadCruce Reciproco Clasifica Controles;do
  nice -n 19 lean -j1 -s 65536 -M5100 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -40 "$n.log"; exit 1; }
  if grep -En 'sorryAx|error:|warning:|native_decide|Lean.ofReduceBool' "$n.log";then exit 2;fi
  nice -n 19 leanchecker -v "$n" >"relectura_$n.log" 2>&1 || { tail -20 "relectura_$n.log";exit 3; }
  grep -Fx "replaying $n" "relectura_$n.log"
done
for thm in familiaCompleta familia universal;do
  grep -Fx "'Libro.Gemelos.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" FamiliaTotal.log
done
for thm in Clasifica:realizable Clasifica:clasificacion UnicidadCruce:unico Reciproco:necesario Reciproco:siYSoloSi Controles:excluye37 Controles:caso{13,29,53,173,229,293,733};do
  grep -Fxq "'Libro.Gemelos.${thm#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "${thm%:*}.log"
done
echo 'Se verificaron los 15 módulos de la prueba general.'
