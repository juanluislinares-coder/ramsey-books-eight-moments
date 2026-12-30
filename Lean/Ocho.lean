import Nucleo
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {A B : M ι} {h : ℤ}

lemma Wreg (r : Reg (2*h) B) : Reg (h*(4*h+1)) (W h B) := by
  intro i
  have a := r.Zgrado i
  unfold grado at a ⊢
  simp only [wap,sum_sub_distrib,←mul_sum,sum_ite_eq,mem_univ,if_true,a]
  ring

lemma Wdiag (s : Simple B) (r : Reg (2*h) B) (i : ι) : W h B i i=h := by
  rw [wap,s.diagonal,r i,if_pos rfl];ring

lemma cauchyIgual (s : Simple B) (r : Reg (2*h) B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2)
    {v : ι → ℤ} (nz : v≠0) (tot : (∑ i,v i)=0)
    (ev : W h B *ᵥ v=(h*(4*h+1)) • v)
    (eq : (W h B*W h B).trace=2*(h*(4*h+1))^2) : liso h B := by
  let n : ℤ := Fintype.card ι
  let c := h*(4*h+1)
  have cn : 0<c := by unfold c;positivity
  have nn : 0<n := by unfold n;omega
  have nk := normaPos nz
  have res := residual tot (Wreg r) ev (simW h s)
  rw [eq,sub_self,mul_zero] at res
  have e (i j : ι) :
      n*norma v*W h B i j = c*(norma v+n*v i*v j) := by
    have u := (sum_eq_zero_iff_of_nonneg
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp res i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp u j (mem_univ _)))
  have fix (i : ι) : n*v i*v i=norma v := by
    have u := e i i
    rw [Wdiag s r] at u
    have a : n*h=2*c := by unfold n c;rw [ord];ring
    apply mul_left_cancel₀ cn.ne'
    linear_combination (norma v)*a-u
  intro i j a
  have e2 : v i=v j := by
    have k : v i^2=v j^2 := by
      apply mul_left_cancel₀ nn.ne'
      rw [sq,sq,← mul_assoc,← mul_assoc,fix,fix]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with u|u
    · exact u
    have n0 : i≠j := by intro t;subst j;rw [s.diag] at a;contradiction
    have d : 0<W h B i j := by
      have j0 : 0≤(B*B) i j := by
        rw [mul_apply]
        exact sum_nonneg fun t _ => mul_nonneg
          (by rcases s.bin i t with y|y <;> omega) (by rcases s.bin t j with y|y <;> omega)
      rw [wap,if_neg n0,Z,add_apply,a];omega
    have z := e i j
    rw [u,mul_neg,neg_mul,fix,add_neg_cancel,mul_zero] at z
    exact ((mul_pos (mul_pos nn nk) d).ne' z).elim
  funext t
  apply mul_left_cancel₀ (mul_pos nn nk).ne'
  rw [e,e,e2]

theorem ocho (s : Simple A) (e : Exacto (2*h) A) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2) (sing : A.det=0)
    (eq : (W h (D (2*h) A)*W h (D (2*h) A)).trace=2*(h*(4*h+1))^2) :
    Pareja h (D (2*h) A) := by
  obtain ⟨v,nz,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  have r : Reg (4*h) A := by intro i;rw [e.1];ring
  obtain ⟨tot,ev⟩ := eigen s r p z
  obtain ⟨sd,rd⟩ := deficit s e (by omega)
  apply (particion sd rd p ord).mp
  exact (criterioDos sd rd).mpr (cauchyIgual sd rd p ord nz tot ev eq)

lemma bruto (s : Simple B) (r : Reg (2*h) B)
    (ord : (Fintype.card ι:ℤ)=8*h+2) (a : Pareja h B) :
    (W h B*W h B).trace=2*(h*(4*h+1))^2 := by
  obtain ⟨l,_,_,w⟩ := a
  have f (i : ι) : (W h B*W h B) i i=h*(h*(4*h+1)) := by
    rw [mul_apply,←Wreg r i,grado,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [simW h s j i,w]
    split <;> ring
  rw [trace]
  simp only [Matrix.diag,f,sum_const,nsmul_eq_mul,card_univ,ord]
  ring

theorem transporteOcho (a : Simple A) (b : Simple B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2)
    (e : Exacto (2*h) A) (w : Pareja h (D (2*h) A))
    (sing : B.det=0)
    (same : ∀ t : ℕ, t≤8 → (A^t).trace=(B^t).trace) :
    Exacto (2*h) B ∧ Pareja h (D (2*h) B) := by
  have l : 0<2*h := by omega
  have y : coste (2*h) A=coste (2*h) B := by
    rw [coste,coste,same 2 (by omega),same 3 (by omega),same 4 (by omega)]
  have f := (caracteriza l b).mp (y.symm.trans ((caracteriza l a).mpr e))
  have o : (Fintype.card ι:ℤ)=4*(2*h)+2 := by omega
  obtain ⟨sa,ra⟩ := deficit a e o
  refine ⟨f,ocho b f p ord sing ?_⟩
  have q (i : ℕ) (x : i≤4) : (D (2*h) A ^ i).trace=(D (2*h) B ^ i).trace := by
    simpa using levanta a b e f o same 0 i (by omega)
  have z (C : M ι) : (W h C*W h C).trace =
      ((C^4).trace+(C^3).trace-h*(C^2).trace)+
      ((C^3).trace+(C^2).trace-h*(C^1).trace)-
      h*((C^2).trace+(C^1).trace-h*(C^0).trace) := by
    have u := trW h C 0 (W h C)
    rw [trDosW,trDosW,trDosW,pow_zero,one_mul] at u
    simpa only [pow_zero] using u
  rw [←bruto sa ra ord w,z,z,q 4 (by decide),q 3 (by decide),q 2 (by decide),
    q 1 (by decide),q 0 (by decide)]

end Libro.Huella
#print axioms Libro.Huella.ocho
#print axioms Libro.Huella.transporteOcho
