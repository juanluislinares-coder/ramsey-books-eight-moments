import ModeloOcho
namespace Libro.Ocho
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Huella Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}


def Espectro (s : Simple A) (h : ℕ) : Prop :=
  ∀ f : ℝ → ℝ,(∑ i,f ((hreal s).eigenvalues i))=ref h f

theorem reconoce (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) (top : T A 8 ≤ obj h 8) : Espectro s h := by
  obtain ⟨i,hi⟩ := principal s ph ord r
  let t : Finset ι := univ.erase i
  let x : ι → ℝ := (hreal s).eigenvalues
  let μ := dif t x (2*h) (negR (u h)) (negR (v h)) (posR (u h)) (posR (v h))
  have formula (f : ℝ → ℝ) : μ f = (∑ j,f (x j))-ref h f := by
    rw [←add_sum_erase univ (fun j => f (x j)) (mem_univ i)]
    have hx : x i=4*h := hi
    rw [hx]
    simp only [μ,dif,ref,LinearMap.coe_mk,AddHom.coe_mk,t,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have eq (k : ℕ) : μ (pot k)=T A k-obj h k := by
    rw [formula,sumaEig s];rfl
  have n : t.card=4*(2*h)+1 := by
    unfold t
    rw [card_erase_of_mem (mem_univ i),card_univ,ord];omega
  have low : ∀ k : ℕ,k<8 → μ (pot k)=0 := by
    intro k hk
    by_cases z : k=0
    · subst k
      rw [formula]
      simp [pot,ref,ord];ring
    · rw [eq,r k (by omega) (by omega),sub_self]
  have up : μ (pot 8)≤0 := by rw [eq];exact sub_nonpos.mpr top
  intro f
  have w := cinco (raices (uv ph).1).1 (raices (uv ph).2).1
    (raices (uv ph).1).2.1 (raices (uv ph).2).2.1 n low up f
  exact sub_eq_zero.mp ((formula f).symm.trans w)

lemma iguales (s : Simple A) (e : Espectro s h) (k : ℕ) : T A k=obj h k := by
  rw [sumaEig s]
  exact e (pot k)

theorem minimo (s : Simple A) (ph : 0<h) (ord : Fintype.card ι=8*h+2)
    (r : Siete A h) :
    obj h 8 ≤ T A 8 ∧ (T A 8=obj h 8 ↔ Espectro s h) := by
  have w := reconoce s ph ord r
  exact ⟨le_of_not_gt (fun g => g.ne (iguales s (w g.le) 8)),
    fun e => w e.le,fun e => iguales s e 8⟩

lemma singular (s : Simple A) (e : Espectro s h) : A.det=0 := by
  obtain ⟨i,hi⟩ : ∃ i,(hreal s).eigenvalues i=0 := by
    by_contra! g
    have q := e (fun x => if x=0 then 1 else 0)
    simp only [g,if_false,sum_const_zero,ref,LinearMap.coe_mk,AddHom.coe_mk,
      if_true] at q
    have u : 0 ≤ (if 4*(h:ℝ)=0 then (1:ℝ) else 0) := by split <;> norm_num
    have w (x : ℝ) : 0 ≤ (if x=0 then (1:ℝ) else 0) := by split <;> norm_num
    have pos := mul_nonneg (show 0≤2*(h:ℝ) by positivity)
      (add_nonneg (add_nonneg (add_nonneg (w (negR (Libro.Ocho.u h))) (w (negR (v h))))
         (w (posR (Libro.Ocho.u h)))) (w (posR (v h))))
    linarith
  have z : (realM A).det=0 := by
    rw [(hreal s).det_eq_prod_eigenvalues]
    exact prod_eq_zero (mem_univ i) (by simp [hi])
  rw [realM,← RingHom.map_det] at z
  simpa using z

end
end Libro.Ocho

#print axioms Libro.Ocho.minimo
#print axioms Libro.Ocho.reconoce
#print axioms Libro.Ocho.singular
