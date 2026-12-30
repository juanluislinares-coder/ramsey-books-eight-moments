import Vecindad
import Mathlib.FieldTheory.Finite.Basic
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

lemma dosCuadrados {x a b : ℤ} (xp : (p:ℤ)=x^2+4) (hab : (p:ℤ)=a^2+b^2)
    (e : 2 ∣ b) : b=2 ∨ b= -2 := by
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : Nat.Prime p)
  have pos : 0 < (p:ℤ) := by nlinarith
  have d : (p:ℤ) ∣ (2*a-b*x)*(2*a+b*x) := by
    refine ⟨4-b^2,?_⟩
    linear_combination b^2*xp-4*hab
  have aux (y : ℤ) (yp : (p:ℤ)=y^2+4) (dy : (p:ℤ) ∣ 2*a-b*y) : b^2=4 := by
    have u : (p:ℤ) ∣ (a-(b/2)*y) := by
      have t : (p:ℤ) ∣ 2*(a-(b/2)*y) := by
        rw [mul_sub,← mul_assoc,Int.mul_ediv_cancel' e]
        exact dy
      have nd : ¬(p:ℤ) ∣ 2 := by
        intro z
        have l := Int.le_of_dvd (by norm_num : (0:ℤ)<2) z
        nlinarith
      exact (pr.dvd_or_dvd t).resolve_left nd
    have sq : (2*a-b*y)^2+(a*y+2*b)^2=(p:ℤ)^2 := by
      calc
        _ = (a^2+b^2)*(y^2+4) := by ring
        _ = _ := by rw [← yp,← hab,sq]
    have low : -(p:ℤ)<a-(b/2)*y ∧ a-(b/2)*y<(p:ℤ) := by
      have f : 2*(a-(b/2)*y)=2*a-b*y := by rw [mul_sub,← mul_assoc,Int.mul_ediv_cancel' e]
      rw [← f] at sq
      constructor <;> nlinarith [sq_nonneg (a*y+2*b)]
    have z : a-(b/2)*y=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs u (by omega)
    have y0 : 2*a=b*y := by
      have m := congrArg (fun v : ℤ => 2*v) (sub_eq_zero.mp z)
      simpa only [← mul_assoc,Int.mul_ediv_cancel' e] using m
    apply mul_left_cancel₀ (ne_of_gt pos)
    calc
      (p:ℤ)*b^2 = (b*y)^2+4*b^2 := by rw [yp];ring
      _ = (p:ℤ)*4 := by rw [← y0,hab];ring
  have k : b^2=4 := by
    rcases pr.dvd_or_dvd d with z|z
    · exact aux x xp z
    · exact aux (-x) (by simpa using xp) (by simpa using z)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (show b^2=(2:ℤ)^2 by norm_num;exact k)

structure Ciclo (h : ℕ) (g : K) : Prop where
  tam : p=4*h+1
  grande : 3 ≤ h
  impar : Odd h
  nz : g≠0
  genera : ∀ x : K, x≠0 → ∃ n : ℕ, g^n=x
  ord : orderOf g=4*h

theorem raizBase (t : p=4*h+1) :
    ∃ g : K, g≠0 ∧ (∀ x : K, x≠0 → ∃ n : ℕ, g^n=x) ∧ orderOf g=4*h := by
  obtain ⟨g,f⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod p)ˣ)
  refine ⟨g,g.ne_zero,?_,?_⟩
  · intro x hx
    obtain ⟨n,u⟩ := (Submonoid.mem_powers_iff _ _).mp (f (Units.mk0 x hx))
    exact ⟨n,by simpa using congrArg (fun z : (ZMod p)ˣ => (z:K)) u⟩
  · have a : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := by
      intro x
      obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (f x)
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) n
    rw [orderOf_units,orderOf_eq_card_of_forall_mem_zpowers a,Nat.card_units,
      Nat.card_eq_fintype_card,ZMod.card,t]
    omega

theorem generador (t : p=4*h+1) (l : 3≤h) (o : Odd h) : ∃ g : K, Ciclo h g := by
  obtain ⟨g,n,f,k⟩ := raizBase t
  exact ⟨g,t,l,o,n,f,k⟩

variable {g : ZMod p}
lemma menosBase (l : 3≤h) (k : orderOf g=4*h) : g^(2*h)= -1 := by
  have u : (g^(2*h))^2=1 := by
    rw [← pow_mul,show 2*h*2=4*h by omega,← k,pow_orderOf_eq_one]
  refine (sq_eq_one_iff.mp u).resolve_left ?_
  intro z
  have d := orderOf_dvd_of_pow_eq_one z
  rw [k] at d
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) d

lemma Ciclo.menos (c : Ciclo h g) : g^(2*h)= -1 := menosBase c.grande c.ord

theorem signos (c : Ciclo h g) :
    ∃ W : K → ℤ, W 0=0 ∧ (∀ i, i≠0 → W i=1 ∨ W i= -1) ∧
      (∀ i,W (g*(g*i))= -W i) ∧ (∀ i,W (-i)= -W i) ∧
      (∀ n : ℕ,W (g^n)=(if n%4<2 then 1 else -1)) := by
  classical
  let W : K → ℤ := fun i => if hi : i=0 then 0 else
    if (c.genera i hi).choose % 4 < 2 then 1 else -1
  have k (n : ℕ) : W (g^n)=(if n%4<2 then 1 else -1) := by
    have a := pow_ne_zero n c.nz
    simp only [W,dif_neg a]
    have e := (c.genera _ a).choose_spec
    have f : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [c.ord]; have := c.grande;omega)
    have y := f.pow_eq_pow_iff_modEq.mp e
    rw [c.ord] at y
    rw [show (c.genera _ a).choose % 4=n%4 from y.of_dvd (dvd_mul_right _ _)]
  refine ⟨W,by simp [W],?_,?_,?_,k⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := c.genera i hi
    rw [k];split <;> simp
  · intro i
    by_cases a : i=0
    · simp [a,W]
    obtain ⟨n,rfl⟩ := c.genera i a
    rw [show g*(g*g^n)=g^(n+2) by ring,k,k]
    split_ifs <;> omega
  · intro i
    by_cases a : i=0
    · simp [a,W]
    obtain ⟨n,rfl⟩ := c.genera i a
    rw [show -(g^n)=g^(2*h+n) by rw [pow_add,c.menos,neg_one_mul],k,k]
    obtain ⟨j,hj⟩ := c.impar
    split_ifs <;> omega

end Libro.Gemelos
#print axioms Libro.Gemelos.dosCuadrados
#print axioms Libro.Gemelos.signos
