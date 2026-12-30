# Ocho momentos para reconocer un espectro en el problema de Ramsey para libros

**Eight moments for spectral recognition in book Ramsey graphs**

[Juan Luis Linares Oyarzún](https://orcid.org/0009-0007-6510-8409) · S1N · v1.0.0 · 2026-12-30 · [DOI 10.5281/zenodo.25796120](https://doi.org/10.5281/zenodo.25796120)

[Artículo en español](Articulo.pdf) · [English paper](Article.pdf) · [Antecedentes por resultado / Prior work by result](ANTECEDENTES.md) · [Lean](Lean) · [Verificación / Audit](VERIFICACION.txt)

Fijamos el orden 8h+2 y el polinomio objetivo (1). La coincidencia de las primeras ocho trazas reconoce todo el espectro sin suponer de antemano regularidad, singularidad ni una partición. El exceso sobre la octava traza objetivo, fijadas las siete primeras, equivale a ocho veces el exceso de ciclos de cuatro vértices en el déficit. El modelo existe exactamente cuando hay un grafo de conferencia de orden 4h+1.

Fix the order 8h+2 and the target polynomial (1). The first eight matching traces recover the full spectrum without assuming regularity, singularity or a partition. With the first seven traces fixed, the excess over the target eighth trace equals eight times the excess of four-cycles in the deficit graph. The model is realisable exactly when there is a conference graph of order 4h+1.

| Orden 26 / Order 26 | Primeras siete trazas / First seven traces | Octava / Eighth | Ciclos del déficit / Deficit four-cycles |
|---|---|---:|---:|
| N | Coinciden / Match | 430 121 016 | 156 |
| Y | Coinciden / Match | 430 121 224 | 182 |
| X | Coinciden / Match | 430 121 016 | 156 |

N e Y prueban la insuficiencia de siete trazas. N y X tienen todas las trazas iguales y no son isomorfos. N and Y show that seven traces are insufficient. N and X have identical traces at every order and are nonisomorphic.

| Prueba / Proof | Lean |
|---|---|
| Lema y teorema 1 / Lemma and Theorem 1 | Libro.Ocho.cinco, minimo, octavo, ochoSinHipotesis |
| Existencia en ambos sentidos / Existence in both directions | Libro.Orden.realizacionOcho |
| Dos pares distintos / Two distinct pairs | Libro.Ocho.agudo, Libro.Orden.ciclos26, Libro.Orden.testigo13 |
| Recuentos / Counts | Libro.Huella.marcaTres, marcaCuatro |
| Cota y caso de igualdad / Bound and equality case | Libro.Ocho.optimoPiso, componentes, desconexo |

Los 17 módulos del suplemento de grafos están incluidos en los 50. Los cuatro programas de cálculo auxiliares quedan fuera del cómputo de módulos de prueba. The 50 modules include the 17 in the companion graph supplement. Four auxiliary computations are separate from the proof modules.

El criterio de isomorfía y el par N,X proceden del [artículo de grafos críticos cospectrales](https://doi.org/10.5281/zenodo.25795983). The isomorphism criterion and the pair N,X are given in the [companion paper on cospectral critical graphs](https://doi.org/10.5281/zenodo.25795983).

## Reproducción · Reproduction

En una copia limpia del suplemento, use zsh, shasum y un proyecto de Lake que ya tenga compilada Mathlib v4.29.1 con Lean 4.29.1. Indique la ruta de ese proyecto en MATHLIB_PROJECT. La revisión de Mathlib utilizada es 5e932f97dd25535344f80f9dd8da3aab83df0fe6. El verificador comprueba las huellas, compila los módulos, los vuelve a leer con leanchecker y compara el informe con VERIFICACION.txt. Se esperan 50 módulos y 103 consultas de axiomas.

Use a clean copy, zsh, shasum and a Lake project with Mathlib v4.29.1 already built for Lean 4.29.1. Set MATHLIB_PROJECT to its path. The verifier checks the hashes, compiles the sources, replays the modules with leanchecker and compares the audit against VERIFICACION.txt. Expect 50 modules and 103 axiom reports.

```sh
supplement="$PWD"
(cd "$MATHLIB_PROJECT" && lake env zsh "$supplement/verificar.zsh")
```

Para regenerar los PDF desde esta carpeta, use pdfLaTeX. To rebuild the papers in this folder, use pdfLaTeX.

```sh
mkdir -p build/pdf
for pass in 1 2 3; do
  pdflatex -output-directory=build/pdf -no-shell-escape -halt-on-error Ocho.tex
  pdflatex -output-directory=build/pdf -no-shell-escape -halt-on-error Eight.tex
done
```

## Créditos y licencias · Credits and licences

Juan Luis Linares Oyarzún planteó el problema y dirigió el estudio con asistencia de Codex y Claude. Deducimos los enunciados específicos del artículo y no hemos podido confirmar si ya se publicaron. La verificación formal acredita las declaraciones indicadas. La prioridad y el arbitraje científico externo siguen abiertos.

Juan Luis Linares Oyarzún posed the problem and directed the study with assistance from Codex and Claude. We derived the specific statements in this paper and could not confirm whether they had appeared before. Formal verification covers the indicated declarations. Priority and independent peer review remain open.

© 2026 Juan Luis Linares Oyarzún. Artículo, fuentes LaTeX y documentación / article, LaTeX sources and documentation [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Código y pruebas Lean / code and Lean proofs [Apache 2.0](LICENSE-Apache-2.0.txt).
