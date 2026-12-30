import Balance
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open BookTheorem
variable {A : M ι} {m : ℕ}

def color (A : M ι) (i j : ι) : Bool := decide (A i j=1)
lemma Simple.rojas (g : Simple A) (i j : ι) :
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

lemma Simple.azules (g : Simple A) (i j : ι) (n : i≠j) (c : A i j=0) :
    (bluePages (color A) i j:ℤ)=(Fintype.card (ι):ℤ)-(∑ k,A i k)-(∑ k,A j k)+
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


theorem evita (pos : 1≤m) (ord : Fintype.card ι=4*m+2) (g : Simple A)
    (eq : coste m A=0) : Avoids m (m+1) (color A) := by
  have e := (caracteriza (m:=m) (by omega) g).mp eq
  intro i j n
  have u := e.2 i j n
  simp only [Z,add_apply] at u
  constructor
  · intro a
    have r : A i j=1 := of_decide_eq_true a
    have d := g.rojas i j
    omega
  · intro a
    have r : A i j=0 := (g.bin i j).resolve_right (of_decide_eq_false a)
    have d := g.azules i j n r
    have s := e.1 i
    have t := e.1 j
    unfold grado at s t
    omega

theorem critico (pos : 1≤m) (ord : Fintype.card ι=4*m+2) (g : Simple A)
    (eq : coste m A=0) : Avoids m (m+1) (color A) ∧ BookRamsey m (m+1) (4*m+3) := by
  refine ⟨evita pos ord g eq,?_⟩
  constructor
  · have u := upper_closed m (m+1) pos (.inr (.inl rfl))
    rwa [show 2*(m+(m+1))+1=4*m+3 by omega] at u
  · intro l hm
    change Forces _ _ (Fin l) at hm
    by_contra! menor
    have k : l≤Fintype.card (ι) := by rw [ord];omega
    let e : Fin l ↪ ι := (Fin.castLEEmb k).trans (Fintype.equivFin _).symm.toEmbedding
    have f (i j : ι) : color A i j=color A j i := by
      simp only [color,g.sim i j]
    obtain ⟨i,j,n,⟨r,y⟩|⟨r,y⟩⟩ := Forces.mono e hm _ f
    · exact (not_lt.mpr y) ((evita pos ord g eq i j n).1 r)
    · exact (not_lt.mpr y) ((evita pos ord g eq i j n).2 r)


end Libro.Huella
#print axioms Libro.Huella.critico
