#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
shasum -a 256 -c --quiet FUENTES.sha256
[[ $(ls *.lean|wc -l) -eq 16 ]]
zsh comprobar_lean.zsh
zsh revisar_modelo.zsh
[[ $(grep -h -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' *.log|wc -l) -eq 37 ]]
echo 'OK · 16 / 16 Lean · 16 / 16 leanchecker · 37 / 37 #print axioms'
