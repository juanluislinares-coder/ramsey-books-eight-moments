import Bloques
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

open BookTheorem
variable {A : Grande p}

structure Grafo (A : Grande p) : Prop where
  bin : ∀ i j, A i j=0 ∨ A i j=1
  sim : ∀ i j, A i j=A j i
  diag : ∀ i, A i i=0

def color (A : Grande p) (i j : V p) : Bool := decide (A i j=1)

lemma Datos.grafo (b : Datos h N X) : Grafo (R N X) := by
  have q := opuesta b.tam b.reg
  constructor
  · rintro (i|i) (j|j)
    · exact q.bin (j-i)
    · exact b.bin (j-i)
    · exact b.bin (i-j)
    · exact b.reg.bin (j-i)
  · rintro (i|i) (j|j)
    · exact congrArg (fun m : Mat p => m j i) (cSim q)
    · rfl
    · rfl
    · exact congrArg (fun m : Mat p => m j i) (cSim b.reg)
  · rintro (i|i)
    · change alt N (i-i)=0
      rw [sub_self,q.origen]
    · change N (i-i)=0
      rw [sub_self,b.reg.origen]

lemma Grafo.rojas (g : Grafo A) (i j : V p) :
    (redPages (color A) i j:ℤ)=(A*A) i j := by
  rw [redPages,pagesOf,card_filter,Nat.cast_sum,mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [g.sim k j]
  by_cases x : k=i
  · simp [x,g.diag]
  by_cases y : k=j
  · simp [y,g.diag]
  rcases g.bin i k with l|l <;> rcases g.bin j k with r|r <;>
    simp [color,x,y,l,r]

lemma Grafo.azules (g : Grafo A) (i j : V p) (n : i≠j) (c : A i j=0) :
    (bluePages (color A) i j:ℤ)=(Fintype.card (V p):ℤ)-(∑ k,A i k)-(∑ k,A j k)+
      (A*A) i j-1-1 := by
  rw [bluePages,pagesOf,card_filter,Nat.cast_sum,mul_apply]
  trans ∑ k, (1-A i k-A j k+A i k*A k j-(if k=i then 1 else 0)-(if k=j then 1 else 0))
  · refine sum_congr rfl fun k _ => ?_
    rw [g.sim k j]
    by_cases x : k=i
    · simp [x,g.diag,n,c,g.sim j i]
    by_cases y : k=j
    · simp [y,g.diag,Ne.symm n,c]
    rcases g.bin i k with l|l <;> rcases g.bin j k with r|r <;>
      simp [color,x,y,l,r]
  · simp [sum_sub_distrib,sum_add_distrib]

lemma diagonal (r : Regular h N) (i : V p) : marca h N i i=4*(h:ℤ) := by
  cases i with
  | inl i | inr i =>
    change Kdiag h N i i=_
    rw [diagAp r,if_pos rfl,sub_self,r.origen]
    ring

lemma fueraDiag (r : Regular h N) (i j : V p) (n : i≠j) : marca h N i j≤2*(h:ℤ) := by
  rcases i with i|i <;> rcases j with j|j
  · change Kdiag h N i j≤_
    rw [diagAp r,if_neg (by simpa using n : i≠j)]
    rcases r.bin (j-i) with a|a <;> omega
  · change 2*(h:ℤ)*1≤2*(h:ℤ); simp
  · change 2*(h:ℤ)*1≤2*(h:ℤ); simp
  · change Kdiag h N i j≤_
    rw [diagAp r,if_neg (by simpa using n : i≠j)]
    rcases r.bin (j-i) with a|a <;> omega

lemma gradoTotal (b : Datos h N X) (i : V p) : ∑ j,R N X i j=4*(h:ℤ) := by
  have g := b.grafo
  have v := congrArg (fun m : Grande p => m i i) (identidad b)
  change (_ + _ : Grande p) i i = marca h N i i at v
  rw [add_apply,g.diag,add_zero,mul_apply,diagonal b.reg] at v
  rw [← v]
  refine sum_congr rfl fun j _ => ?_
  rw [g.sim j i]
  rcases g.bin i j with z|z <;> simp [z]

lemma tamV (p : ℕ) [Fact (Nat.Prime p)] : Fintype.card (V p)=2*p := by
  simp [V,ZMod.card,two_mul]

theorem evita (b : Datos h N X) : Avoids (2*h) (2*h+1) (color (R N X)) := by
  intro i j n
  have g := b.grafo
  have u := fueraDiag b.reg i j n
  rw [← identidad b,add_apply] at u
  constructor
  · intro a
    have r : R N X i j=1 := of_decide_eq_true a
    have d := g.rojas i j
    omega
  · intro a
    have r : R N X i j=0 := (g.bin i j).resolve_right (of_decide_eq_false a)
    have d := g.azules i j n r
    rw [gradoTotal b,gradoTotal b,tamV] at d
    have := b.tam
    omega

theorem exacto (b : Datos h N X) : BookRamsey (2*h) (2*h+1) (2*p+1) := by
  have a := b.grande
  have t := b.tam
  constructor
  · have u := upper_closed (2*h) (2*h+1) (by omega) (.inr (.inl rfl))
    rwa [show 2 * (2*h+(2*h+1))+1=2*p+1 by omega] at u
  · intro m hm
    change Forces _ _ (Fin m) at hm
    by_contra! l
    have k : m≤Fintype.card (V p) := by rw [tamV];omega
    let e : Fin m ↪ V p := (Fin.castLEEmb k).trans (Fintype.equivFin _).symm.toEmbedding
    have f (i j : V p) : color (R N X) i j=color (R N X) j i := by
      simp only [color,b.grafo.sim i j]
    obtain ⟨i,j,n,⟨r,y⟩|⟨r,y⟩⟩ := Forces.mono e hm _ f
    · exact (not_lt.mpr y) ((evita b i j n).1 r)
    · exact (not_lt.mpr y) ((evita b i j n).2 r)

end Libro.Gemelos
#print axioms Libro.Gemelos.evita
#print axioms Libro.Gemelos.exacto
