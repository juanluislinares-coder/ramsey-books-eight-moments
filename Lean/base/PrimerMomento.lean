import Cuarticas
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

variable {g : ZMod p}

def momento (X : F p) (k : ℕ) : K := ∑ i : K, (X i:K)*i^k

lemma anula (a : K) (na : a≠0) (f : ∀ i,X (a*i)=X i) {k : ℕ} (d : a^k≠1) :
    momento X k=0 := by
  have w : a^k*momento X k=momento X k := by
    rw [momento,mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a na) _ _ fun i => ?_
    change _=(X (a*i):K)*(a*i)^k
    rw [f,mul_pow];ring
  exact (mul_eq_zero.mp (show (a^k-1)*momento X k=0 by rw [sub_mul,one_mul,w,sub_self])).resolve_left
    (sub_ne_zero.mpr d)

lemma giraCuatro (c : Ciclo h g) (r : Clases g N X) (i : K) : X (g^4*i)=X i := by
  by_cases z : i=0
  · simp [z]
  obtain ⟨n,rfl⟩ := c.genera i z
  rw [← pow_add,r.cuartos,r.cuartos,show (4+n)%4=n%4 by omega]

lemma Ciclo.corto (c : Ciclo h g) (k : ℕ) (l : 0<k) (u : k<4*h) : g^k≠1 := by
  intro eq
  have d := orderOf_dvd_of_pow_eq_one eq
  rw [c.ord] at d
  exact Nat.not_dvd_of_pos_of_lt l u d

lemma valor (c : Ciclo h g) (r : Clases g N X) : momento X h=(h:K)*(1+g^h) := by
  let F₀ := fun i : K => (X i:K)*i^h
  let S := fun i : K => F₀ i+F₀ (g*i)+F₀ (g^2*i)+F₀ (g^3*i)
  have per (i : K) : F₀ (g^4*i)=F₀ i := by
    dsimp only [F₀]
    rw [giraCuatro c r,mul_pow,← pow_mul,← c.ord,pow_orderOf_eq_one,one_mul]
  have rot (i : K) : S (g*i)=S i := by
    dsimp only [S]
    rw [show g*(g*i)=g^2*i by ring,show g^2*(g*i)=g^3*i by ring,
        show g^3*(g*i)=g^4*i by ring,per]
    ring
  have v : S 1=1+g^h := by
    have a := r.cuartos 0
    have b := r.cuartos 1
    have d := r.cuartos 2
    have e := r.cuartos 3
    norm_num at a b d e
    simp [S,F₀,a,b,d,e]
  have y (i : K) (ni : i≠0) : S i=1+g^h := by
    obtain ⟨n,rfl⟩ := c.genera i ni
    clear ni
    induction n with
    | zero => simpa using v
    | succ n ih => rw [pow_succ',rot,ih]
  have suma (a : K) (na : a≠0) : ∑ i,F₀ (a*i)=momento X h :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a na) _ _ fun _ => rfl
  have tot : ∑ i,S i=(4:K)*momento X h := by
    simp only [S,sum_add_distrib,suma _ c.nz,suma _ (pow_ne_zero 2 c.nz),suma _ (pow_ne_zero 3 c.nz)]
    change momento X h + _ + _ + _ = _
    ring
  have lh := c.grande
  have z : S 0=0 := by simp [S,F₀,zero_pow (by omega : h≠0)]
  rw [← add_sum_erase _ _ (mem_univ 0),z,zero_add,
    sum_congr (s₂:=univ.erase 0) (g:=fun _ => 1+g^h) rfl (fun j b => y j (mem_erase.mp b).1),
    sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
    show p-1=4*h by have := c.tam;omega,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at tot
  have four : (4:K)≠0 := by
    have hp := c.tam
    exact_mod_cast (show ((4:ℕ):K)≠0 from (ZMod.natCast_eq_zero_iff _ _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  exact mul_left_cancel₀ four tot.symm

lemma comunes (b : Gemela h N X) : ∑ i,N i*X i=(h:ℤ) := by
  have a : ∑ i,N i*X i=∑ i,N i*X (-i) :=
    Fintype.sum_equiv (Equiv.neg K) _ _ fun i => by
      change N i*X i=N (-i)*X (- -i)
      rw [neg_neg,b.reg.sim]
  have d (i : K) : N i*X i+N i*X (-i)=N i := by
    rw [← mul_add,b.sesgo]
    by_cases z : i=0
    · simp [z,b.reg.origen]
    · simp [z]
  have u := sum_congr (s₁:=univ) rfl (fun i _ => d i)
  rw [sum_add_distrib,← a,b.reg.suma] at u
  omega

lemma distancia (b : Gemela h N X) :
    (univ.filter (fun i => N i≠X i)).card=2*h := by
  have f (i : K) : ((if N i≠X i then 1 else 0:ℕ):ℤ)=N i+X i-2*(N i*X i) := by
    rcases b.reg.bin i with a|a <;> rcases b.bin i with d|d <;> norm_num [a,d]
  apply Nat.cast_injective (R:=ℤ)
  rw [card_filter,Nat.cast_sum]
  simp only [f,sum_sub_distrib,sum_add_distrib,←mul_sum,b.peso,b.reg.suma,comunes b]
  push_cast
  ring

structure Separacion (h : ℕ) (g : K) (N X : F p) : Prop where
  cambios : (univ.filter (fun i => N i≠X i)).card=2*h
  previos : ∀ k : ℕ,0<k → k<h → momento N k=0 ∧ momento X k=0
  primero : momento N h=0 ∧ momento X h=(h:K)*(1+g^h) ∧ momento X h≠0

theorem separa (b : Gemela h N X) (c : Ciclo h g) (r : Clases g N X) :
    Separacion h g N X := by
  have lh := c.grande
  have hp := c.tam
  have menor (k : ℕ) (l : 0<k) (u : k≤h) : momento N k=0 := by
    apply anula _ (pow_ne_zero 2 c.nz) r.gira
    rw [← pow_mul]
    exact c.corto _ (by omega) (by omega)
  refine ⟨distancia b,?_,menor _ (by omega) le_rfl,valor c r,?_⟩
  · intro k l u
    refine ⟨menor k l u.le,anula _ (pow_ne_zero 4 c.nz) (giraCuatro c r) ?_⟩
    rw [← pow_mul]
    exact c.corto _ (by omega) (by omega)
  · rw [valor c r]
    apply mul_ne_zero
    · exact (ZMod.natCast_eq_zero_iff _ _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    · intro eq
      have z : g^h= -1 := by linear_combination eq
      apply c.corto (2*h) (by omega) (by omega)
      rw [Nat.mul_comm,pow_mul,z]
      norm_num

end Libro.Gemelos
#print axioms Libro.Gemelos.separa
#print axioms Libro.Gemelos.valor
