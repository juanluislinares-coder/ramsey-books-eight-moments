#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
export LC_ALL=C
shasum -a 256 -c --quiet MANIFEST.sha256
cd Lean
zsh revisar.zsh
zsh Aritmetica/verificar.zsh
zsh Umbral/replicar.zsh
zsh Refinamiento/extras.zsh
zsh Complemento/verificar.zsh
find . -name '*.log' -exec grep -hE '^replaying |depends on axioms:' {} + | sort > AUDIT.txt
cmp AUDIT.txt ../VERIFICACION.txt
echo "OK · Lean + leanchecker"
