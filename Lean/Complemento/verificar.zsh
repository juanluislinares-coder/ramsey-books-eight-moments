#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
ulimit -s 60000
export LEAN_PATH="$PWD:$PWD/../Refinamiento:$PWD/../Umbral:$PWD/../Aritmetica:$PWD/..:$PWD/../base:${LEAN_PATH:-}"
lean --version |grep -F 'version 4.29.1,'
shasum -a 256 -c --quiet ADICIONES.sha256
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom|unsafe)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
modulos=(Filas13)
total=3
if [[ -f CierreComun.lean ]];then
  modulos+=(Bloque Duplicar Trazas Componentes Recorridos Enlace13 CierreComun Desconexion)
  total=19
fi
[[ $(ls *.lean | wc -l) -eq $#modulos ]]
for n in $modulos;do
  nice -n 19 lean -j1 -M4700 -s 65536 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -30 "$n.log";exit 1;}
  if grep -E 'warning:|error:|sorryAx|native_decide|Lean.ofReduceBool' "$n.log";then exit 2;fi
  nice -n 19 leanchecker -v "$n" >"relee_$n.log" 2>&1 || { tail -30 "relee_$n.log";exit 3;}
  grep -Fx "replaying $n" "relee_$n.log"
  grep -F 'depends on axioms: ' "$n.log"
done
[[ $(grep -hF 'depends on axioms: ' *.log | wc -l) -eq $total ]]
if grep -h 'depends on axioms: ' *.log|grep -vE 'depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$';then exit 4;fi
echo "OK. $#modulos modules, $#modulos kernel replays, $total axiom reports."
