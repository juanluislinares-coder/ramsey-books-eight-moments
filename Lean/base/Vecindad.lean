import BaseLibros

/- Un transversal de las parejas de una involución en un grafo de conferencia. -/
namespace Libro.Solapes.Vecindad
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h : ℤ} {M : ι → ι → ℤ} {X : ι → ℤ} {s : ι ≃ ι} {o : ι}
set_option maxHeartbeats 2200000

def grado (M : ι → ι → ℤ) (X : ι → ℤ) (i : ι) : ℤ := ∑ j,M i j*X j

structure Conferencia (h : ℤ) (M : ι → ι → ℤ) : Prop where
  tam : (Fintype.card ι:ℤ)=4*h+1
  bin : ∀ i j,M i j=0 ∨ M i j=1
  diag : ∀ i,M i i=0
  sim : ∀ i j,M i j=M j i
  regular : ∀ i,∑ j,M i j=2*h
  comun : ∀ i j,∑ k,M k i*M k j=(if j=i then h else 0)+h-M i j

structure Mitad (h : ℤ) (s : ι ≃ ι) (o : ι) (X : ι → ℤ) : Prop where
  bin : ∀ i,X i=0 ∨ X i=1
  peso : ∑ i,X i=2*h
  toma : ∀ i,X i+X (s i)=1-(if i=o then 1 else 0)

lemma segundo (c : Conferencia h M) (a : Mitad h s o X)
    (r : ∀ i,X i=1 → grado M X i=h-1) :
    ∑ i,grado M X i^2=4*h^3+2*h := by
  have f (j : ι) : ∑ i,M i j*grado M X i=h*X j+2*h*h-grado M X j := by
    unfold grado
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ k, ((if k=j then h else 0)+h-M j k)*X k := by
        refine sum_congr rfl fun k _ => ?_
        rw [← c.comun,sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by
        simp only [sub_mul,add_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,
          sum_ite_eq',mem_univ,if_true,← mul_sum,a.peso]
        ring
  calc
    _ = ∑ i,∑ j,(M i j*grado M X i)*X j := by
      refine sum_congr rfl fun i _ => ?_
      rw [sq]
      conv_lhs => lhs;unfold grado
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (2*h*h+1)*X j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul,f]
      rcases a.bin j with b|b
      · simp [b]
      · rw [r j b,b];ring
    _ = _ := by rw [← mul_sum,a.peso];ring

theorem varianza (c : Conferencia h M) (a : Mitad h s o X)
    (r : ∀ i,X i=1 → grado M X i=h-1) :
    ∑ i,(grado M X i-h)^2=h^2+2*h := by
  have su : ∑ i,grado M X i=2*h*(2*h) := by
    unfold grado
    rw [sum_comm]
    have f (j : ι) : ∑ i,M i j*X j=2*h*X j := by
      rw [← sum_mul,← c.regular j]
      congr 1
      exact sum_congr rfl fun i _ => c.sim i j
    simp_rw [f]
    rw [← mul_sum,a.peso]
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,segundo c a r,← sum_mul,← mul_sum,su,
    sum_const,card_univ,nsmul_eq_mul,c.tam]
  ring

lemma opuestos (c : Conferencia h M) (a : Mitad h s o X)
    (aut : ∀ i j,M (s i) (s j)=M i j) (i : ι) :
    grado M X i + grado M X (s i) = 2*h-M i o := by
  have f : grado M X (s i)=∑ j,M i j*X (s j) := by
    symm
    exact Fintype.sum_equiv s _ _ fun j => by rw [aut]
  rw [f,grado,← sum_add_distrib]
  simp_rw [← mul_add,a.toma,mul_sub,mul_one,mul_ite,mul_zero]
  rw [sum_sub_distrib,c.regular,sum_ite_eq',if_pos (mem_univ _),mul_one]

theorem imposible (hh : 3 ≤ h) (c : Conferencia h M) (a : Mitad h s o X)
    (aut : ∀ i j,M (s i) (s j)=M i j) (fijo : s o=o) :
    ∃ i, X i=1 ∧ grado M X i ≠ h-1 := by
  by_contra! r
  have lim (i : ι) : (grado M X i-h)^2 ≤ 1 := by
    have u := opuestos c a aut i
    by_cases e : i=o
    · subst i
      rw [fijo,c.diag] at u
      rw [show grado M X o=h by omega]
      simp
    have w := a.toma i
    rw [if_neg e] at w
    rcases a.bin i with b|b
    · rw [r (s i) (by omega)] at u
      rcases c.bin i o with l|l
      · rw [show grado M X i=h+1 by omega];ring_nf;exact le_rfl
      · rw [show grado M X i=h by omega];simp
    · rw [r i b];ring_nf;exact le_rfl
  have v : ∑ i,(grado M X i-h)^2 ≤ ∑ _i : ι,(1:ℤ) := sum_le_sum fun i _ => lim i
  rw [varianza c a r,sum_const,card_univ,nsmul_eq_mul,c.tam] at v
  nlinarith

end Libro.Solapes.Vecindad
#print axioms Libro.Solapes.Vecindad.varianza
#print axioms Libro.Solapes.Vecindad.imposible
