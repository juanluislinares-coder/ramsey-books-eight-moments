import Ciclos
namespace Libro.Huella
open Matrix Finset
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι}

def vecinosDos (A : M ι) (i j : ι) := univ.filter fun k => A i k=1 ∧ A k j=1

omit [DecidableEq ι] in
lemma numeroDos (s : Simple A) (i j : ι) :
    (A*A) i j=((vecinosDos A i j).card:ℤ) := by
  rw [mul_apply, vecinosDos, ←sum_boole]
  apply sum_congr rfl
  intro k _
  rcases s.bin i k with h|h <;> rcases s.bin k j with g|g <;> simp [h,g]

omit [DecidableEq ι] in
lemma apartados (s : Simple A) {i j k : ι} (a : k ∈ vecinosDos A i j) :
    i≠k ∧ k≠j := by
  obtain ⟨_,b,c⟩ := mem_filter.mp a
  exact ⟨by rintro rfl; simp [s.diag] at b, by rintro rfl; simp [s.diag] at c⟩

omit [DecidableEq ι] in
/-- i,k,j is a triangle with marked origin and direction. -/
theorem marcaTres (s : Simple A) :
    seisT A=∑ i, ∑ j, if A j i=1 then ((vecinosDos A i j).card:ℤ) else 0 := by
  unfold seisT
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases s.bin j i with e|e <;> simp [e,numeroDos s]

/-- For i ≠ j choose two distinct common neighbours k,l in that order.
This counts i,k,j,l with a specified origin and direction, allowing chords. -/
theorem marcaCuatro (s : Simple A) :
    ochoQ A=∑ i, ∑ j, if i=j then 0 else
      ∑ k ∈ vecinosDos A i j, (((vecinosDos A i j).erase k).card:ℤ) := by
  unfold ochoQ
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i=j
  · simp [e]
  simp only [if_neg e,numeroDos s]
  symm
  let u := vecinosDos A i j
  calc
    _ = ∑ _k ∈ u, ((u.card:ℤ)-1) := by
        apply sum_congr rfl
        intro k hk
        have p := card_pos.mpr (show u.Nonempty from ⟨k,hk⟩)
        change ((u.erase k).card:ℤ) = _
        rw [card_erase_of_mem hk, Nat.cast_sub p, Nat.cast_one]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Libro.Huella
#print axioms Libro.Huella.apartados
#print axioms Libro.Huella.marcaTres
#print axioms Libro.Huella.marcaCuatro
