#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
export LEAN_PATH="$PWD:$PWD/../Aritmetica:$PWD/..:$PWD/../base:${LEAN_PATH:-}"
ulimit -s 60000
(cd ..;shasum -a 256 -c --quiet SOURCE.sha256 EXTENSION.sha256)
shasum -a 256 -c --quiet OCHO.sha256
lean --version
lean --version |grep -q 'version 4.29.1,'
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom|unsafe)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
unidades=(Cotas Rigidez ModeloOcho Minimo Enlace CierreOcho Frontera Matriz26 Valores Optimo)
informes=()
for n in $unidades;do
 informes+=("$n.log")
 nice -n 19 lean -j1 -s 65536 -M4600 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -36 "$n.log";exit 1; }
 if grep -E 'warning:|error:|sorryAx|native_decide|Lean.ofReduceBool' "$n.log";then exit 2;fi
 nice -n 19 leanchecker -v "$n" >"relee_$n.log" 2>&1 || { tail -18 "relee_$n.log";exit 3; }
 grep -Fx "replaying $n" "relee_$n.log"
 grep -F 'depends on axioms: ' "$n.log"
done
[[ $(grep -h 'depends on axioms: ' $informes|wc -l) -eq 17 ]]
if grep -h 'depends on axioms: ' $informes|grep -vE 'depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$';then exit 4;fi
nice -n 19 lean -j1 -M1200 Tabula.lean >tablas.log
grep '^| ' Matriz26.lean |grep -v '^| _' >datos.log
cmp datos.log tablas.log
echo 'OK. 10 modules, 10 kernel replays, 17 axiom reports, 8 packed matrix rows regenerated.'
