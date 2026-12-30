import Balance
import Mathlib.Analysis.Matrix.Spectrum
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {A B : M ι}

noncomputable def realM (A : M ι) := (Int.castRingHom ℝ).mapMatrix A

lemma hreal (g : Simple A) : (realM A).IsHermitian := by
  ext i j
  simp [realM, RingHom.mapMatrix_apply, g.sim j i]

lemma traspaso (A : M ι) (k : ℕ) :
    ((A^k).trace : ℝ)=((realM A)^k).trace := by
  rw [realM,← map_pow]
  simp [RingHom.mapMatrix_apply,trace,Matrix.diag]

theorem momentos (g : Simple A) (b : Simple B) (c : A.charpoly=B.charpoly) (k : ℕ) :
    (A^k).trace=(B^k).trace := by
  have u := hreal g
  have v := hreal b
  have f := (u.eigenvalues_eq_eigenvalues_iff v).mpr
    (show (realM A).charpoly=(realM B).charpoly by
      rw [realM,realM,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
        charpoly_map,charpoly_map,c])
  apply Int.cast_injective (α:=ℝ)
  rw [traspaso,traspaso]
  conv_lhs => rw [u.spectral_theorem,← map_pow,trace_map]
  conv_rhs => rw [v.spectral_theorem,← map_pow,trace_map]
  rw [f]

theorem mismoCoste (g : Simple A) (b : Simple B) (c : A.charpoly=B.charpoly) (m : ℤ) :
    coste m A=coste m B := by
  rw [coste,coste,momentos g b c 2,momentos g b c 3,momentos g b c 4]

end Libro.Huella
#print axioms Libro.Huella.momentos
#print axioms Libro.Huella.mismoCoste
