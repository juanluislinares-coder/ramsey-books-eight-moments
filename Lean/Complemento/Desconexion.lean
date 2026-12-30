import Componentes
namespace Libro.Ocho
open Huella Finset Matrix
noncomputable section
set_option maxHeartbeats 2000000

/-- Maximisation over the integer parameter in the local bound. -/
theorem optimoPiso (r h t : ℤ) (p : 1 < r) :
    pisoCiclos r h t ≤ pisoCiclos r h (4*h^2/(r-1)) := by
  let d := 4*h^2/(r-1)
  let e := 4*h^2%(r-1)
  have he : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hq : e < r-1 := Int.emod_lt_of_pos _ (by omega)
  have eq : 4*h^2 = (r-1)*d+e := (Int.mul_ediv_add_emod _ _).symm
  change pisoCiclos r h t ≤ pisoCiclos r h d
  have dif : pisoCiclos r h d-pisoCiclos r h t =
      r*((t-d)*((r-1)*(t-d+1)-2*e)) := by
    unfold pisoCiclos
    rw [show 8*h^2=2*((r-1)*d+e) by linarith]
    ring
  rw [←sub_nonneg,dif]
  apply mul_nonneg (by omega)
  rcases lt_trichotomy t d with a|a|a
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega)
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)).trans (by omega)))
  · simp [a]
  · exact mul_nonneg (by omega) (sub_nonneg.mpr (by
      have z := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ t-d+1 by omega) (show 0 ≤ r-1 by omega)
      omega))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℤ}
def costoBloque (h : ℤ) (A : M ι) :=
  cuentaBloque A + 5*h^2*(Fintype.card ι:ℤ) - (h*(4*h+1))^2

theorem bloqueCero (s : Simple A) (g : Reg (2*h) A) (ph : 0<h) (p : 1 < Fintype.card ι) :
    0 ≤ costoBloque h A ∧
    (costoBloque h A=0 ↔ (Fintype.card ι:ℤ)=4*h+1 ∧ Z A=h • (1+uno ι)) := by
  let r : ℤ := Fintype.card ι
  let e := 4*h^2%(r-1)
  let d := 4*h^2/(r-1)
  have pr : 1 < r := by unfold r; exact_mod_cast p
  have he : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hq : e < r-1 := Int.emod_lt_of_pos _ (by omega)
  have eq : 4*h^2 = (r-1)*d+e := (Int.mul_ediv_add_emod _ _).symm
  have bd : h^2*(r-(4*h+1))^2 ≤ (r-1)*costoBloque h A := by
    have k : pisoCiclos r h d ≤ cuentaBloque A := (cotaEntera s g d).1
    have v := mejoraRedondeo r h d e eq
    have pe : 0 ≤ r*e*(r-1-e) := mul_nonneg (mul_nonneg (by omega) he) (by omega)
    have l := mul_le_mul_of_nonneg_left k (show 0 ≤ r-1 by omega)
    unfold costoBloque
    change _ ≤ (r-1)*(cuentaBloque A + 5*h^2*r - (h*(4*h+1))^2)
    linarith
  have nn := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans bd
  refine ⟨nonneg_of_mul_nonneg_right nn (by omega), ?_⟩
  have specs (n : (Fintype.card ι:ℤ)=4*h+1) :
      (costoBloque h A=0 ↔ cuentaBloque A=pisoCiclos (Fintype.card ι) h h) ∧
      pisoCiclos (Fintype.card ι) h h=pisoCiclos (Fintype.card ι) h (h-1) := by
    unfold costoBloque pisoCiclos
    rw [n]
    exact ⟨by constructor <;> intro <;> linarith, by ring⟩
  constructor
  · intro c
    rw [c, mul_zero] at bd
    have n : (Fintype.card ι:ℤ)=4*h+1 := by
      change r=_
      by_contra u
      exact (not_lt_of_ge bd) (mul_pos (sq_pos_of_pos ph) (sq_pos_of_ne_zero (sub_ne_zero.mpr u)))
    obtain ⟨j,l⟩ := specs n
    have f := j.mp c
    have m := (cotaEntera s g h).2.mp f
    have b := (cotaEntera s g (h-1)).2.mp (f.trans l)
    refine ⟨n, ?_⟩
    ext i j
    by_cases a : i=j
    · subst j
      simp [s.diagonal,g i,uno,two_mul,mul_two]
    · have u := m i j a
      have v := b i j a
      simp [Matrix.one_apply_ne a,uno]
      omega
  · rintro ⟨n,z⟩
    apply (specs n).1.mpr
    apply (cotaEntera s g h).2.mpr
    intro i j a
    left
    simp [z, Matrix.one_apply_ne a,uno]

variable {κ : Type} [Fintype κ] {V : κ → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Disconnected case. The blocks can be arbitrary regular pieces.
At zero excess exactly two pieces remain and both are conference graphs. -/
theorem desconexo (A : ∀ i, M (V i)) (ph : 0<h) (s : ∀ i, Simple (A i))
    (g : ∀ i, Reg (2*h) (A i)) (r : ∀ i, 1 < Fintype.card (V i))
    (ord : ∑ i, (Fintype.card (V i):ℤ) = 2*(4*h+1)) (u : 2 ≤ Fintype.card κ) :
    let B := (∑ i, cuentaBloque (A i))-4*(4*h+1)*(2*h)*h*(h-1)
    0 ≤ B ∧ (B=0 ↔ Fintype.card κ=2 ∧
      ∀ i, (Fintype.card (V i):ℤ)=4*h+1 ∧ Z (A i)=h • (1+uno (V i))) := by
  let f (i : κ) := costoBloque h (A i)
  have nn (i : κ) (_ : i ∈ univ) : 0 ≤ f i := (bloqueCero (s i) (g i) ph (r i)).1
  have z : (∑ i, f i)=0 ↔ ∀ i, (Fintype.card (V i):ℤ)=4*h+1 ∧
      Z (A i)=h • (1+uno (V i)) := by
    rw [sum_eq_zero_iff_of_nonneg nn]
    simp only [mem_univ,true_implies]
    exact forall_congr' fun i => (bloqueCero (s i) (g i) ph (r i)).2
  let c := (h*(4*h+1))^2
  have pc : 0 < c := by unfold c; positivity
  have eq : (∑ i, cuentaBloque (A i))-4*(4*h+1)*(2*h)*h*(h-1) =
      ((Fintype.card κ:ℤ)-2)*c+∑ i, f i := by
    simp only [f,c,costoBloque,sum_sub_distrib,sum_add_distrib,←mul_sum,ord,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  have a : 0 ≤ ((Fintype.card κ:ℤ)-2)*c := mul_nonneg (by omega) pc.le
  have b := sum_nonneg nn
  dsimp only
  rw [eq,←z]
  refine ⟨add_nonneg a b, ?_⟩
  constructor
  · intro t
    have w : ((Fintype.card κ:ℤ)-2)*c=0 := by omega
    have y := (mul_eq_zero.mp w).resolve_right pc.ne'
    exact ⟨by omega,by omega⟩
  · rintro ⟨two,zero⟩
    simp [two,zero]

end
end Libro.Ocho
#print axioms Libro.Ocho.optimoPiso
#print axioms Libro.Ocho.bloqueCero
#print axioms Libro.Ocho.desconexo

