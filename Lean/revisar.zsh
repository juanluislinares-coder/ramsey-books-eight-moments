#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
ulimit -s 60000
shasum -a 256 -c --quiet SOURCE.sha256
(cd base; zsh verificar_lean.zsh)
export LEAN_PATH="$PWD:$PWD/base:${LEAN_PATH:-}"
if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)|Lean.ofReduceBool' *.lean;then exit 1;fi
unidadesLean=(Balance Criticos Espectral Familia Defecto EnergiaD Particion Nucleo Ocho Cierre)
informesLean=()
for n in $unidadesLean;do
  informesLean+=("$n.log")
  nice -n 19 lean -j1 -s 65536 -M5100 -o "$n.olean" "$n.lean" >"$n.log" 2>&1 || { tail -30 "$n.log"; exit 1; }
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool|native_decide' "$n.log";then exit 2;fi
  nice -n 19 leanchecker -v "$n" >"relee_$n.log" 2>&1 || { tail -20 "relee_$n.log";exit 3; }
  grep -Fx "replaying $n" "relee_$n.log"
  grep -F 'depends on axioms: ' "$n.log"
done
[[ $(grep -h 'depends on axioms: ' $informesLean|wc -l) -eq 20 ]]
if grep -h 'depends on axioms: ' $informesLean|grep -vE 'depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$';then exit 4;fi
for n in Encuentra Control;do
 nice -n 19 lean -j1 -s 65536 -M2000 "$n.lean" >"$n.log" 2>&1
 cat "$n.log"
done
cmp Control.log Control.expected
echo 'OK 26 modules checked and replayed, 57 axiom reports, two additional executable checks.'
