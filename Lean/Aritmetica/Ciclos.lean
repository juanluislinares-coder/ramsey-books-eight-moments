import Ocho
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℤ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

-- Ordered cycles with a distinguished start and direction.
def seisT (A : M ι) := ∑ i,∑ j,(A*A) i j*A j i
def ochoQ (A : M ι) := ∑ i,∑ j,if i=j then 0 else (A*A) i j*((A*A) i j-1)

lemma trTres : (A^3).trace=seisT A := by
  rw [pow_succ,sq,trace]
  simp only [Matrix.diag,mul_apply,seisT]

lemma trCuatro (s : Simple A) (r : Reg (2*h) A) :
    (A^4).trace=ochoQ A+(Fintype.card ι:ℤ)*(2*h)*(4*h-1) := by
  have sy (i j : ι) : (A*A) j i=(A*A) i j := by
    have u := s.simZ j i
    rw [Z,add_apply,add_apply,s.sim j i] at u
    exact add_right_cancel u
  have zz (i : ι) : (A*A) i i=2*h := by
    simpa only [Z,add_apply,s.diag,add_zero,r i] using s.diagonal i
  have rr (i : ι) : (∑ j,(A*A) i j)=(2*h)^2 := by
    have u := r.Zgrado i
    simp only [grado,Z,add_apply,sum_add_distrib,show (∑ j,A i j)=2*h from r i] at u
    exact add_right_cancel u
  have ff (i j : ι) : (A*A) i j * (A*A) j i =
      (if i=j then 0 else (A*A) i j*((A*A) i j-1)) + (A*A) i j +
        (if i=j then (2*h)*(2*h-1) else 0) := by
    rw [sy i j]
    by_cases u : i=j
    · subst j;rw [if_pos rfl,if_pos rfl,zz];ring
    · rw [if_neg u,if_neg u];ring
  rw [show A^4=A*A*(A*A) by rw [show 4=2*2 from rfl,pow_mul,sq (A^2),sq],trace,ochoQ]
  simp only [Matrix.diag,show ∀ i : ι, (A*A*(A*A)) i i = ∑ j,(A*A) i j*(A*A) j i from
      fun _ => Matrix.mul_apply,ff,sum_add_distrib,rr,sum_ite_eq,mem_univ,if_true,
      sum_const,card_univ,nsmul_eq_mul]
  ring

lemma cuentaCiclos (s : Simple A) (r : Reg (2*h) A) :
    (W h A*W h A).trace=ochoQ A+2*seisT A+5*h^2*(Fintype.card ι:ℤ) := by
  have u := trW h A 0 (W h A)
  rw [trDosW,trDosW,trDosW,pow_zero,one_mul] at u
  have z : (A^1).trace=0 := by simp [trace,Matrix.diag,s.diag]
  have d : (A^2).trace=(Fintype.card ι:ℤ)*(2*h) := by
    rw [s.dos];simp only [show ∀ i,grado A i=2*h from r,sum_const,card_univ,nsmul_eq_mul]
  simp only [Nat.zero_add,show 2+2=4 from rfl,show 2+1=3 from rfl,
      show 1+1=2 from rfl,trace_one,trCuatro s r,trTres,z,d] at u
  rw [u];ring

theorem extremo (s : Simple A) (r : Reg (2*h) A) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2)
    {v : ι → ℤ} (nz : v≠0) (tot : (∑ i,v i)=0) (ev : A *ᵥ v=(2*h) • v) :
    8*(4*h+1)*h^2*(h-1) ≤ ochoQ A+2*seisT A ∧
    (ochoQ A+2*seisT A=8*(4*h+1)*h^2*(h-1) ↔ Pareja h A) := by
  have y : W h A *ᵥ v=(h*(4*h+1)) • v := by
    rw [W,sub_mulVec,smul_mulVec,one_mulVec,Z,add_mulVec,←mulVec_mulVec,ev,mulVec_smul,ev,
        smul_smul,←add_smul,←sub_smul]
    congr 1
    ring
  have g : (W h A*W h A).trace-2*(h*(4*h+1))^2 =
    ochoQ A+2*seisT A-8*(4*h+1)*h^2*(h-1) := by rw [cuentaCiclos s r,ord];ring
  constructor
  · have q : 0 ≤ ((Fintype.card ι:ℤ)*norma v)^2*
        ((W h A*W h A).trace-2*(h*(4*h+1))^2) := by
      rw [←residual tot (Wreg r) y (simW h s)]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    have u : 0<(Fintype.card ι:ℤ) := by omega
    have l := normaPos nz
    rw [g] at q
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right q (by positivity))
  · constructor
    · intro eq
      apply (particion s r p ord).mp
      apply (criterioDos s r).mpr
      exact cauchyIgual s r p ord nz tot y (by omega)
    · intro d
      rw [bruto s r ord d] at g
      omega
end Libro.Huella
#print axioms Libro.Huella.cuentaCiclos
#print axioms Libro.Huella.extremo
