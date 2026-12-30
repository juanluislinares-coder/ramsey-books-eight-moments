import Ciclos
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℤ}

def pisoCiclos (r h d : ℤ) := r*d*(8*h^2-(r-1)*(d+1))
theorem saldoEntero (s : Simple A) (r : Reg (2*h) A) (d : ℤ) :
    ochoQ A+2*seisT A-pisoCiclos (Fintype.card ι) h d =
      ∑ i,∑ j, falta (d+1) A i j := by
  have q := balance (d+1) s
  rw [coste,trCuatro s r,trTres,s.dos] at q
  simp only [show ∀ i,grado A i=2*h from r,sum_const,card_univ,nsmul_eq_mul] at q
  unfold pisoCiclos
  linear_combination q

theorem cotaEntera (s : Simple A) (r : Reg (2*h) A) (d : ℤ) :
    pisoCiclos (Fintype.card ι) h d ≤ ochoQ A+2*seisT A ∧
    (ochoQ A+2*seisT A=pisoCiclos (Fintype.card ι) h d ↔
      ∀ i j, i≠j → Z A i j=d ∨ Z A i j=d+1) := by
  rw [←sub_nonneg,←sub_eq_zero (a:=ochoQ A+2*seisT A) (b:=pisoCiclos _ _ _)]
  rw [saldoEntero s r]
  have nn (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ j, falta (d+1) A i j :=
    sum_nonneg fun j _ => faltaPos _ _ i j
  refine ⟨sum_nonneg nn,?_,?_⟩
  · intro t i j n
    have v := (sum_eq_zero_iff_of_nonneg nn).mp t i (mem_univ _)
    have w := (sum_eq_zero_iff_of_nonneg (fun k _ => faltaPos (d+1) A i k)).mp v j (mem_univ _)
    rw [falta,if_neg n,F,mul_eq_zero] at w
    omega
  · intro t
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases n : i=j
    · simp [falta,n]
    rcases t i j n with e|e <;> rw [falta,if_neg n,F,e] <;> ring

theorem mejoraRedondeo (r h d e : ℤ) (q : 4*h^2=(r-1)*d+e) :
    (r-1)*(pisoCiclos r h d+5*h^2*r-(h*(4*h+1))^2) =
      h^2*(r-(4*h+1))^2+r*e*(r-1-e) := by
  rw [show e=4*h^2-(r-1)*d by linarith]
  unfold pisoCiclos;ring

end
end Libro.Ocho

#print axioms Libro.Ocho.saldoEntero
#print axioms Libro.Ocho.cotaEntera
#print axioms Libro.Ocho.mejoraRedondeo
