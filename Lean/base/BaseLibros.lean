import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- build/LibroGeneral.lean
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
open Finset BigOperators

/-! # A general theorem on book Ramsey numbers, and 65 values

A red/blue coloring of the complete graph on `V` is a symmetric function `r : V → V → Bool`
(`true` = red); its diagonal is never used. The book `B_k` is `k` triangles sharing one edge.
A red `B_k` exists iff some red edge has at least `k` common red neighbors, and likewise for blue.

Main statements, for two books with `a ≤ b` pages and `m = a + b`:
* `rule`: the two-circle coloring given by `A = -A` and `|B| = a` avoids a red `B_a` and a blue `B_b` iff the cyclic
  autocorrelations of two words satisfy `C_P(j) + C_Q(j) ≤ 0` for every `j ≠ 0`.
* `parabola`: then `(b-a)² + 3r² ≤ 2(a+b) - 1`, where `r = 2|A| - m + 1`.
* `general`: then `R(B_a, B_b)` is `2(a+b) + 1` or `2(a+b) + 2`.
* `general_exact`: and it is `2(a+b) + 1` for `b - a ≤ 4`, under the arithmetic conditions in `Closed`.
The 65 values at the end are instances of `general_exact`. Both values of `general` occur: `R(B_1, B_1) = 6`,
`R(B_2, B_5) = 16` and `R(B_4, B_6) = 22` are of the second kind.

Upper bounds: Rousseau and Sheehan (1978) for the general one and differences 0 and 1; Dai and Lin for 2; Ardila (2026) for 3 and 4. -/
namespace BookTheorem

/-- Common neighbors of color `c` of `x` and `y`. -/
def pagesOf {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (x y : V) : ℕ :=
  (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ r x z = c ∧ r y z = c)).card

/-- Common red neighbors of `x` and `y`: the pages of the red book on the edge `xy`. -/
abbrev redPages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf true r x y

/-- Common blue neighbors of `x` and `y`. -/
abbrev bluePages {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Bool) (x y : V) : ℕ := pagesOf false r x y

/-- Every coloring of the complete graph on `V` has a red `B_a` or a blue `B_b`. -/
def Forces (a b : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ r : V → V → Bool, (∀ x y, r x y = r y x) →
    ∃ x y, x ≠ y ∧ ((r x y = true ∧ a ≤ redPages r x y) ∨ (r x y = false ∧ b ≤ bluePages r x y))

/-- `R(B_a, B_b) = N`: `N` is the least number of vertices that forces one of the two books. -/
def BookRamsey (a b N : ℕ) : Prop := IsLeast {M : ℕ | Forces a b (Fin M)} N

/-! ## Monotonicity -/

/-- If a set of vertices forces a book, so does every set that contains a copy of it. -/
theorem Forces.mono {a b : ℕ} {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (h : Forces a b V) : Forces a b W := by
  intro r hr
  obtain ⟨x, y, hxy, hb⟩ := h (fun u v => r (f u) (f v)) (fun u v => hr _ _)
  have key (c : Bool) : pagesOf c (fun u v => r (f u) (f v)) x y ≤ pagesOf c r (f x) (f y) := by
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨f.injective.ne hz.1, f.injective.ne hz.2.1, hz.2.2⟩
  refine ⟨f x, f y, f.injective.ne hxy, ?_⟩
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact Or.inl ⟨e, hb.trans (key true)⟩
  · exact Or.inr ⟨e, hb.trans (key false)⟩

/-! ## Upper bounds

The two bounds are due to Ardila (2026): `R(B_{n-3}, B_n) ≤ 4n - 5` if `n - 1` is not a square, and
`R(B_{n-4}, B_n) ≤ 4n - 7` for even `n ≠ 70`. The proofs below are written with the signed matrix `S`.
1. (`total`) The slacks of all the edges add up to `-∑ (3 d² + 2 k d)`, where `d` is red minus blue degree.
2. (in `upper3` and `upper4`) Hence every slack is zero and the coloring is regular; for `k = 4` this uses that the
   neighborhoods of a vertex have an even number of incidences (`even_pages`).
3. (`trace_sq`, `border`) A bordered matrix `H` satisfies `H² = c·I`, so its trace is a multiple of `√c`. -/
section Upper
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The signed adjacency matrix: `1` red, `-1` blue, `0` on the diagonal. -/
def s (r : V → V → Bool) (i j : V) : ℤ := if i = j then 0 else if r i j then 1 else -1

/-- Red degree minus blue degree. -/
def d (r : V → V → Bool) (i : V) : ℤ := ∑ j, s r i j

/-- The inner product of two rows of the signed matrix. -/
def G (r : V → V → Bool) (i j : V) : ℤ := ∑ k, s r i k * s r j k

omit [Fintype V] in
theorem s_symm {r : V → V → Bool} (hr : ∀ i j, r i j = r j i) (i j : V) : s r i j = s r j i := by
  unfold s
  by_cases a : i = j
  · simp [a]
  simp [hr i j, a, Ne.symm a]

/-- The pages of an edge in terms of the signed matrix. -/
theorem pages (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
    (Fintype.card V : ℤ) - 4 + s r i j * (d r i + d r j) + G r i j := by
  have H : 4 * (if r i j then (redPages r i j : ℤ) else bluePages r i j) =
      ∑ k, ((1:ℤ) - (if k = i then 2 else 0) - (if k = j then 2 else 0)
       + s r i j * (s r i k + s r j k) + s r i k * s r j k) := by
    unfold redPages bluePages pagesOf
    rw [card_filter, card_filter]
    push_cast
    cases e : r i j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro k _
    all_goals
      by_cases a : k = i
      · subst k
        simp [s, h, h.symm, hr j i, e]
      by_cases b : k = j
      · subst k
        simp [s, h, h.symm, e]
      cases u : r i k <;> cases v : r j k <;> norm_num [s, h, a, b, Ne.symm a, Ne.symm b, e, u, v]
  rw [H, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← Finset.mul_sum, sum_add_distrib]
  simp [d, G]
  ring

/-- Four times the slack of the edge `ij` (zero on the diagonal), for the difference `k`. -/
def slack (k : ℤ) (r : V → V → Bool) (i j : V) : ℤ :=
  (if i = j then (Fintype.card V : ℤ) else 0) - (G r i j + s r i j * d r i + s r j i * d r j + 2 * k * s r i j + 1)

theorem slack_diag (k : ℤ) (r : V → V → Bool) (i : V) : slack k r i i = 0 := by
  have sq (j : V) : s r i j * s r i j = (1:ℤ) - (if j = i then 1 else 0) := by
    by_cases a : j = i
    · simp [a, s]
    cases b : r i j <;> simp [s, b, Ne.symm a, a]
  unfold slack G
  simp_rw [sq]
  rw [sum_sub_distrib]
  simp [s]

/-- The slack of an edge is four times the number of missing pages. -/
theorem slack_edge (k n : ℤ) (hN : (Fintype.card V : ℤ) = 4 * n - 2 * k + 1) (r : V → V → Bool)
    (hr : ∀ i j, r i j = r j i) (i j : V) (h : i ≠ j) :
    slack k r i j = 4 * (if r i j then n - k - 1 - (redPages r i j : ℤ) else n - 1 - (bluePages r i j : ℤ)) := by
  have a := pages r hr i j h
  rw [hN] at a
  unfold slack
  rw [if_neg h, s_symm hr j i]
  cases e : r i j
  · have t : s r i j = -1 := by simp [s, h, e]
    simp only [e, Bool.false_eq_true, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith
  · have t : s r i j = 1 := by simp [s, h, e]
    simp only [e, ↓reduceIte] at a ⊢
    rw [t] at a ⊢
    linarith

/-- Double counting: the slacks add up to `-∑ (3 d² + 2 k d)`. -/
theorem total (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) :
    ∑ i, ((∑ j, slack k r i j) + (3 * (d r i * d r i) + 2 * k * d r i)) = 0 := by
  have col (i : V) : ∑ j, s r j i = d r i := sum_congr rfl (fun j _ => s_symm hr j i)
  have gram : (∑ i, ∑ j, G r i j) = ∑ k, d r k * d r k := by
    calc
      _ = ∑ i, ∑ k, s r i k * d r k := by
        apply sum_congr rfl
        intro i _
        unfold G
        rw [sum_comm]
        simp_rw [← Finset.mul_sum, col]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← Finset.sum_mul, col]
  have left : (∑ i, ∑ j, s r i j * d r i) = ∑ i, d r i * d r i := by
    simp_rw [← Finset.sum_mul]
    rfl
  have right : (∑ i, ∑ j, s r j i * d r j) = ∑ i, d r i * d r i := by
    rw [sum_comm]
    exact left
  have tot : (∑ i, ∑ j, s r i j) = ∑ i, d r i := rfl
  unfold slack
  simp only [sum_sub_distrib, sum_add_distrib, gram, left, right, ← Finset.mul_sum, tot, sum_ite_eq,
    mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The degree in color `c`. -/
def deg (c : Bool) (r : V → V → Bool) (i : V) : ℕ := (univ.filter (fun j => i ≠ j ∧ r i j = c)).card

theorem deg_add (r : V → V → Bool) (i : V) : (deg true r i : ℤ) + deg false r i = Fintype.card V - 1 := by
  unfold deg
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_add_distrib]
  have e (j : V) : ((if i ≠ j ∧ r i j = true then (1:ℤ) else 0) + if i ≠ j ∧ r i j = false then 1 else 0)
      = 1 - if i = j then 1 else 0 := by
    by_cases a : i = j
    · simp [a]
    cases b : r i j <;> simp [a]
  rw [sum_congr rfl (fun j _ => e j), sum_sub_distrib]
  simp

theorem deg_sub (r : V → V → Bool) (i : V) : d r i = (deg true r i : ℤ) - deg false r i := by
  unfold deg d
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases a : i = j
  · simp [s, a]
  cases b : r i j <;> simp [s, a, b]

/-- With an odd number of vertices, red minus blue degree is even. -/
theorem d_even (r : V → V → Bool) (i : V) (m : ℤ) (hN : (Fintype.card V : ℤ) = 2 * m + 1) : ∃ t : ℤ, d r i = 2 * t := by
  refine ⟨deg true r i - m, ?_⟩
  have a := deg_add r i
  have b := deg_sub r i
  omega

omit [DecidableEq V] in
/-- A symmetric function that vanishes on the diagonal has an even sum. -/
theorem even_sum (f : V → V → ℕ) (sy : ∀ i j, f i j = f j i) (z : ∀ i, f i i = 0) : Even (∑ i, ∑ j, f i j) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  rw [← Fintype.sum_prod_type' (fun i j => (f i j : ZMod 2))]
  refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [sy p.2 p.1]
    exact CharTwo.add_self_eq_zero _
  · intro p _ h e
    have : p.2 = p.1 := congrArg Prod.fst e
    apply h
    rw [this, z]
    rfl
  · intro p _; exact mem_univ _
  · intro p _; rfl

/-- The pages of color `c` on the edges of color `c` at a vertex add up to an even number. -/
theorem even_pages (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) :
    Even (∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0) := by
  have e := even_sum (fun j z => if (i ≠ j ∧ r i j = c) ∧ (i ≠ z ∧ r i z = c) ∧ j ≠ z ∧ r j z = c then 1 else 0)
    (fun j z => by
      refine if_congr ?_ rfl rfl
      rw [hr j z]
      constructor <;> rintro ⟨a, b, h1, h2⟩ <;> exact ⟨b, a, h1.symm, h2⟩)
    (fun j => by simp)
  convert e using 2 with j
  split_ifs with h
  · unfold pagesOf
    rw [card_filter]
    refine sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨a, b, h1, h2⟩; exact ⟨h, ⟨a.symm, h1⟩, b.symm, h2⟩
    · rintro ⟨_, ⟨a, h1⟩, b, h2⟩; exact ⟨a.symm, b.symm, h1, h2⟩
  · symm
    exact sum_eq_zero fun z _ => if_neg fun a => h a.1

/-- If the degree and the largest allowed number of pages are odd, some page is missing at the vertex. -/
theorem missing (c : Bool) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (i : V) (q : ℤ) (hq : Odd q)
    (hd : Odd (deg c r i)) (le : ∀ j, i ≠ j → r i j = c → (pagesOf c r i j : ℤ) ≤ q) :
    1 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
  have e : (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0)
      = deg c r i * q - ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
    unfold deg
    rw [card_filter]
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have od : Odd (∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0) := by
    rw [e]
    have a : Odd ((deg c r i : ℤ) * q) := (by exact_mod_cast hd : Odd (deg c r i : ℤ)).mul hq
    have b : Even ((∑ j, if i ≠ j ∧ r i j = c then pagesOf c r i j else 0 : ℕ) : ℤ) := by
      exact_mod_cast even_pages c r hr i
    exact a.sub_even b
  have nn : 0 ≤ ∑ j, if i ≠ j ∧ r i j = c then q - (pagesOf c r i j : ℤ) else 0 := by
    refine sum_nonneg fun j _ => ?_
    split_ifs with h
    · linarith [le j h.1 h.2]
    · exact le_rfl
  rcases od with ⟨t, ht⟩
  omega

/-- An integral matrix `H` with `H² = c·I`: the square of its trace is `c` times the square of an integer
    with the parity of the order. -/
theorem trace_sq {W : Type} [Fintype W] [DecidableEq W] (H : Matrix W W ℤ) (c : ℤ) (hc : 0 < c)
    (sq : H * H = c • (1 : Matrix W W ℤ)) : ∃ q : ℤ, H.trace ^ 2 = (2 * q - Fintype.card W) ^ 2 * c := by
  let w : ℝ := Real.sqrt c
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have w0 : w ≠ 0 := (Real.sqrt_pos.2 cr).ne'
  have ww : w * w = c := Real.mul_self_sqrt cr.le
  let R : Matrix W W ℝ := H.map (Int.castRingHom ℝ)
  have RR : R * R = (c : ℝ) • (1 : Matrix W W ℝ) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun sq i) j)
    rw [Matrix.mul_apply] at h ⊢
    push_cast at h
    simp only [R, Matrix.map_apply, Int.coe_castRingHom]
    rw [h]
    by_cases ij : i = j <;> simp [ij]
  let P : Matrix W W ℝ := (1/2 : ℝ) • ((1 : Matrix W W ℝ) + w⁻¹ • R)
  have PP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, RR]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← ww]
    field_simp
    ring
  have idem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, PP]
  have pr := (LinearMap.isProj_range_iff_isIdempotentElem _).2 idem
  have tr := pr.trace
  rw [Matrix.trace_toLin'_eq] at tr
  refine ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  set q := Module.finrank ℝ (LinearMap.range (Matrix.toLin' P)) with hq
  have t1 : P.trace = (1/2) * (Fintype.card W + w⁻¹ * R.trace) := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
  have t2 : R.trace = (H.trace : ℝ) := by
    simp [R, Matrix.trace, Matrix.diag]
  rw [t1, t2] at tr
  have t3 : (H.trace : ℝ) = (2 * q - Fintype.card W) * w := by
    field_simp at tr
    linarith
  have : ((H.trace ^ 2 : ℤ) : ℝ) = (((2 * (q:ℤ) - Fintype.card W) ^ 2 * c : ℤ) : ℝ) := by
    push_cast
    rw [t3, ← ww]
    ring
  exact_mod_cast this

/-- Bordering a regular rigid coloring: `S + w·I` with a row and a column of ones and the corner `-(e + w)`. -/
theorem border (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (e w N : ℤ) (hN : (Fintype.card V : ℤ) = N)
    (reg : ∀ i, d r i = e) (rows : ∀ i j, G r i j = (if i = j then N else 0) - 1 - 2 * w * s r i j)
    (hc : (e + w) ^ 2 = w ^ 2) (c0 : 0 < N + w ^ 2) :
    ∃ q : ℤ, (N * w - (e + w)) ^ 2 = (2 * q - (N + 1)) ^ 2 * (N + w ^ 2) := by
  let H : Matrix (Option V) (Option V) ℤ := fun a b => match a, b with
    | none, none => -(e + w)
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => s r i j + if i = j then w else 0
  have row (i : V) : ∑ j, s r i j = e := reg i
  have HH : H * H = (N + w ^ 2) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply]
    rcases a with _ | i <;> rcases b with _ | j
    · simp only [H, mul_one, sum_const, card_univ, nsmul_eq_mul, hN, ↓reduceIte, smul_eq_mul]
      linarith
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [sum_congr rfl (fun k _ => s_symm hr k j), row j]
      ring
    · simp only [H, one_mul, mul_one, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, reduceCtorEq, smul_zero]
      rw [row i]
      ring
    · have t (k : V) : (s r i k + if i = k then w else 0) * (s r k j + if k = j then w else 0)
          = s r i k * s r j k + (if i = k then w * s r k j else 0) + (if k = j then w * s r i k else 0)
            + (if i = k then (if k = j then w * w else 0) else 0) := by
        rw [s_symm hr j k]
        split_ifs <;> ring
      simp only [H, one_mul]
      rw [sum_congr rfl (fun k _ => t k)]
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, Option.some.injEq, smul_eq_mul]
      rw [show (∑ k, s r i k * s r j k) = G r i j from rfl, rows i j]
      split_ifs <;> ring
  obtain ⟨q, hq⟩ := trace_sq H (N + w ^ 2) c0 HH
  refine ⟨q, ?_⟩
  have tr : H.trace = N * w - (e + w) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, H, s, ↓reduceIte, zero_add, sum_const, card_univ,
      nsmul_eq_mul, hN]
    ring
  rw [tr, Fintype.card_option] at hq
  push_cast at hq
  rw [hN] at hq
  exact hq

/-- If all the slacks vanish, the rows of the signed matrix are determined by the degrees. -/
theorem rows_of_slack (k : ℤ) (r : V → V → Bool) (hr : ∀ i j, r i j = r j i) (z : ∀ i j, slack k r i j = 0) (i j : V) :
    G r i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - 2 * k * s r i j - s r i j * (d r i + d r j) := by
  have h := z i j
  unfold slack at h
  rw [s_symm hr j i] at h
  linarith

/-- **Upper bound, difference 3** (Ardila). -/
theorem upper3 (n : ℕ) (hV : Fintype.card V + 5 = 4 * n) (sqf : ¬ IsSquare (n - 1)) : Forces (n - 3) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 3 + 1 := by omega
  have n2 : 2 ≤ n := by omega
  have nn (i j : V) : 0 ≤ slack 3 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 3 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 3) (by rw [hN]; ring)
  have dd (i : V) : 0 ≤ 3 * (d r i * d r i) + 2 * 3 * d r i := by
    obtain ⟨t, ht⟩ := ev i
    rw [ht]
    rcases le_or_gt 0 t with a | a
    · positivity
    · have : t ≤ -1 := by omega
      nlinarith
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sum_nonneg fun j _ => nn i j) (dd i))).1 (total 3 r hr)
  have z (i j : V) : slack 3 r i j = 0 := by
    have a := S i (mem_univ i)
    have b : ∑ j, slack 3 r i j = 0 := by linarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 b j (mem_univ j)
  have two (i : V) : d r i = 0 ∨ d r i = -2 := by
    have a := S i (mem_univ i)
    have b : d r i * (d r i + 2) = 0 := by nlinarith [dd i, sum_nonneg (s := univ) fun j _ => nn i j]
    rcases mul_eq_zero.1 b with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have rows := rows_of_slack 3 r hr z
  -- the coloring is regular: `S` commutes with `S²`
  have reg (i j : V) : d r i = d r j := by
    by_contra ne
    have ij : i ≠ j := fun h => ne (by rw [h])
    have c1 : ∑ k, G r i k * s r k j = ∑ k, s r i k * G r k j := by
      simp only [G, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      rw [s_symm hr k l, s_symm hr k j]
      ring
    have e1 : ∑ k, G r i k * s r k j = (Fintype.card V : ℤ) * s r i j - d r j - 6 * G r i j - d r i * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : G r i k * s r k j = (if i = k then (Fintype.card V : ℤ) * s r k j else 0) - s r j k
          - 6 * (s r i k * s r j k) - d r i * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows i k, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
    have e2 : ∑ k, s r i k * G r k j = (Fintype.card V : ℤ) * s r i j - d r i - 6 * G r i j - d r j * G r i j
        - ∑ k, s r i k * d r k * s r k j := by
      have t (k : V) : s r i k * G r k j = (if k = j then (Fintype.card V : ℤ) * s r i k else 0) - s r i k
          - 6 * (s r i k * s r j k) - d r j * (s r i k * s r j k) - s r i k * d r k * s r k j := by
        rw [rows k j, s_symm hr k j]; split_ifs <;> ring
      rw [sum_congr rfl fun k _ => t k]
      simp only [sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
      rfl
    have e3 : (d r i - d r j) * (G r i j - 1) = 0 := by linarith
    have g1 : G r i j = 1 := by
      rcases mul_eq_zero.1 e3 with h | h
      · exact absurd (by linarith) ne
      · linarith
    have g2 := rows i j
    rw [if_neg ij, g1] at g2
    have sg : s r i j = 1 ∨ s r i j = -1 := by cases e : r i j <;> simp [s, ij, e]
    rcases two i with a | a <;> rcases two j with b | b <;> rcases sg with c | c <;> rw [a, b, c] at g2 <;> omega
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases two v with h | h
  · -- all degrees balanced: a parity contradiction
    have rg (i : V) : d r i = 0 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr 0 3 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have : (6 * (n:ℤ) - 9) ^ 2 = 4 * ((q - 2 * n + 2) ^ 2 * (n + 1)) := by linarith
    have o : Odd ((6 * (n:ℤ) - 9) ^ 2) := Odd.pow ⟨3 * n - 5, by ring⟩
    rw [this] at o
    obtain ⟨t, ht⟩ := o
    omega
  · -- the bordered matrix is a symmetric Hadamard matrix with constant diagonal
    have rg (i : V) : d r i = -2 := (reg i v).trans h
    obtain ⟨q, hq⟩ := border r hr (-2) 1 (4 * n - 2 * 3 + 1) hN rg
      (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
    have m0 : (n:ℤ) - 1 ≠ 0 := by omega
    have : ((n:ℤ) - 1) * ((n - 1) - (q - 2 * n + 2) ^ 2) = 0 := by linarith
    have k2 : (n:ℤ) - 1 = (q - 2 * n + 2) ^ 2 := by
      rcases mul_eq_zero.1 this with a | a
      · exact absurd a m0
      · linarith
    apply sqf
    refine ⟨(q - 2 * n + 2).natAbs, ?_⟩
    zify
    rw [Nat.cast_sub (by omega), abs_mul_abs_self]
    push_cast
    rw [k2]; ring

/-- **Upper bound, difference 4** (Ardila). -/
theorem upper4 (n : ℕ) (hV : Fintype.card V + 7 = 4 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70) :
    Forces (n - 4) n V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * 4 + 1 := by omega
  have nn (i j : V) : 0 ≤ slack 4 r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge 4 n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - 4) (by rw [hN]; ring)
  -- a vertex with `d = -2` misses a red page and a blue page
  have eight (i : V) (h : d r i = -2) : 8 ≤ ∑ j, slack 4 r i j := by
    have a := deg_add r i
    have b := deg_sub r i
    rw [h] at b
    rw [hN] at a
    obtain ⟨t, ht⟩ := en
    have R := missing true r hr i (n - 4 - 1) ⟨t - 3, by omega⟩ ⟨n - 3, by omega⟩
      (fun j ij e => by have : pagesOf true r i j < n - 4 := (bad i j ij).1 e; omega)
    have B := missing false r hr i (n - 1) ⟨t - 1, by omega⟩ ⟨n - 2, by omega⟩
      (fun j ij e => by have : pagesOf false r i j < n := (bad i j ij).2 e; omega)
    have e (j : V) : slack 4 r i j = 4 * ((if i ≠ j ∧ r i j = true then (n:ℤ) - 4 - 1 - (pagesOf true r i j : ℤ) else 0)
        + if i ≠ j ∧ r i j = false then (n:ℤ) - 1 - (pagesOf false r i j : ℤ) else 0) := by
      by_cases ij : i = j
      · subst j; rw [slack_diag]; simp
      rw [slack_edge 4 n hN r hr i j ij]
      cases c : r i j <;> simp [ij]
    rw [sum_congr rfl fun j _ => e j, ← mul_sum, sum_add_distrib]
    linarith
  have g (i : V) : 0 ≤ (∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) ∧
      ((∑ j, slack 4 r i j) + (3 * (d r i * d r i) + 2 * 4 * d r i) = 0 → d r i = 0) := by
    have row := sum_nonneg (s := univ) fun j _ => nn i j
    obtain ⟨t, ht⟩ := ev i
    by_cases t1 : t = -1
    · have h : d r i = -2 := by rw [ht, t1]; norm_num
      have := eight i h
      rw [h]
      constructor
      · linarith
      · intro; linarith
    · rw [ht]
      have p : 0 ≤ t * (3 * t + 4) := by
        rcases le_or_gt 0 t with a | a
        · positivity
        · have : t ≤ -2 := by omega
          nlinarith
      refine ⟨by nlinarith, fun h => ?_⟩
      have : t * (3 * t + 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with a | a
      · rw [a]; norm_num
      · omega
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => (g i).1)).1 (total 4 r hr)
  have rg (i : V) : d r i = 0 := (g i).2 (S i (mem_univ i))
  have z (i j : V) : slack 4 r i j = 0 := by
    have a := S i (mem_univ i)
    rw [rg i] at a
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (by linarith) j (mem_univ j)
  have rows := rows_of_slack 4 r hr z
  obtain ⟨q, hq⟩ := border r hr 0 4 (4 * n - 2 * 4 + 1) hN rg
    (fun i j => by rw [rows i j, rg i, rg j, hN]; ring) (by norm_num) (by omega)
  -- `4n + 9` divides `4 · 289`, so it is 289
  have k1 : 64 * ((n:ℤ) - 2) ^ 2 = (q - 2 * n + 3) ^ 2 * (4 * n + 9) := by linarith
  have k2 : (4 * (n:ℤ) + 9) ∣ 4 * 289 :=
    ⟨(q - 2 * n + 3) ^ 2 - 4 * (4 * n - 25), by linear_combination k1⟩
  have k3 : (4 * n + 9) ∣ 4 * 289 := by exact_mod_cast k2
  have k4 : (4 * n + 9) ∣ 289 := by
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ k3
    rw [show 4 * n + 9 = 1 + 4 * (n + 2) by ring]
    simp
  have k5 : 4 * n + 9 ∈ Nat.divisors (17 ^ 2) := Nat.mem_divisors.2 ⟨by simpa using k4, by norm_num⟩
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 17)] at k5
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at k5
  obtain ⟨x, hx, k6⟩ := k5
  interval_cases x <;> omega
end Upper

/-! ## Lower bound: two circulant blocks

Vertices are pairs (residue modulo `m`, block). The sets `A` and `B` are given as binary numbers.
The two blocks are complementary, as in the work of Ardila.
Block 1 (`false`): red iff the difference is in `A`. Block 2 (`true`): the complement of `A`.
Cross edges: red iff (residue in block 2) - (residue in block 1) is in `B`. -/
section Lower
variable {m : ℕ} [NeZero m]

/-- Membership of a residue in a set written in binary. -/
def bit (A : ℕ) (x : ZMod m) : Bool := Nat.testBit A x.val

def red (A B : ℕ) (p q : ZMod m × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => bit A (q.1 - p.1)
  | false, true  => bit B (q.1 - p.1)
  | true,  false => bit B (p.1 - q.1)
  | true,  true  => decide (q.1 ≠ p.1) && !bit A (q.1 - p.1)

theorem pagesOf_equiv {V : Type} [Fintype V] [DecidableEq V] (c : Bool) (r : V → V → Bool) (σ : V ≃ V)
    (h : ∀ x y, r (σ x) (σ y) = r x y) (x y : V) : pagesOf c r (σ x) (σ y) = pagesOf c r x y := by
  unfold pagesOf
  refine (card_equiv σ fun z => ?_).symm
  simp [h, σ.injective.eq_iff]

/-- Translation of both blocks. -/
def shift (k : ZMod m) : (ZMod m × Bool) ≃ (ZMod m × Bool) :=
  (Equiv.addRight k).prodCongr (Equiv.refl Bool)

omit [NeZero m] in
theorem red_shift (A B : ℕ) (k : ZMod m) (p q : ZMod m × Bool) :
    red A B (shift k p) (shift k q) = red A B p q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  cases b <;> cases e <;> simp [red, shift]

omit [NeZero m] in
theorem red_symm (A B : ℕ) (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (p q : ZMod m × Bool) :
    red A B p q = red A B q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : bit A (c - a) = bit A (a - c) := by rw [← neg_sub, hA]
  by_cases hca : c = a
  · subst hca; cases b <;> cases e <;> simp [red]
  · have hac : ¬ a = c := fun h => hca h.symm
    cases b <;> cases e <;> simp [red, h, hca, hac]

/-- The finite check: the edges at the two base vertices `(0, b)`. -/
abbrev Good (m : ℕ) [NeZero m] (A B a n : ℕ) (b : Bool) (q : ZMod m × Bool) : Prop :=
  q ≠ (0, b) → (red A B (0, b) q = true → redPages (red A B) (0, b) q < a) ∧
    (red A B (0, b) q = false → bluePages (red A B) (0, b) q < n)

/-- **Lower bound.** By translation, the check at the base vertices covers every edge. -/
theorem lower (m A B a n : ℕ) [NeZero m] (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (base : ∀ b q, Good m A B a n b q) : ¬ Forces a n (ZMod m × Bool) := by
  intro h
  obtain ⟨p, q, hpq, hb⟩ := h (red A B) (red_symm A B hA)
  have hp : shift (-p.1) p = (0, p.2) := by
    obtain ⟨a, b⟩ := p; simp [shift]
  have hq : shift (-p.1) q ≠ (0, p.2) := by
    rw [← hp]; exact fun h => hpq ((shift (-p.1)).injective h).symm
  have b := base p.2 (shift (-p.1) q) hq
  rw [← hp, redPages, bluePages, pagesOf_equiv _ _ _ (red_shift A B (-p.1)),
    pagesOf_equiv _ _ _ (red_shift A B (-p.1)), red_shift] at b
  rcases hb with ⟨e, hb⟩ | ⟨e, hb⟩
  · exact absurd (b.1 e) (not_lt.2 hb)
  · exact absurd (b.2 e) (not_lt.2 hb)
/-! ### A fast version of the finite check

The same counts done with binary numbers: a neighborhood is a number, a translation is a rotation of its
digits, and the pages of an edge are the ones of a bitwise "and". `good_of_check` proves that this version
implies the original one. -/

/-- How many of the `k` lowest binary digits of `W` are ones. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, W => W % 2 + pop k (W / 2)

theorem pop_eq (k W : ℕ) : pop k W = ∑ z ∈ range k, if Nat.testBit W z = true then 1 else 0 := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ', pop, ih, add_comm]
    congr 1
    · exact sum_congr rfl fun z _ => by rw [Nat.testBit_succ]
    · rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one W with h | h <;> simp [h]

/-- The lowest `m` digits of the result are the cyclic rotation by `x` places of the `m` digits of `W`
    (`rot_bit`). Higher digits may remain and are never read. -/
def rot (m W x : ℕ) : ℕ := (W ||| (W <<< m)) >>> (m - x)

theorem rot_bit {m W x z : ℕ} (hW : W < 2 ^ m) (hx : x < m) (hz : z < m) :
    Nat.testBit (rot m W x) z = Nat.testBit W ((z + (m - x)) % m) := by
  rw [rot, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, add_comm (m - x) z]
  rcases lt_or_ge (z + (m - x)) m with h | h
  · rw [Nat.mod_eq_of_lt h]; simp [not_le.2 h]
  · have e : (z + (m - x)) % m = z + (m - x) - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have w : Nat.testBit W (z + (m - x)) = false :=
      Nat.testBit_lt_two_pow (hW.trans_le (Nat.pow_le_pow_right (by norm_num) h))
    rw [e, w]; simp [h]

/-- The residues `y` such that `(y, f)` is a neighbor of color `c` of `(0, e)` (`true` = red).
    `C` is the set of the opposites of `B`. -/
def nb (m A B C : ℕ) : Bool → Bool → Bool → ℕ
  | true,  false, false => A
  | true,  false, true  => B
  | true,  true,  false => C
  | true,  true,  true  => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, false => (2 ^ m - 1) ^^^ (A ||| 1)
  | false, false, true  => (2 ^ m - 1) ^^^ B
  | false, true,  false => (2 ^ m - 1) ^^^ C
  | false, true,  true  => A

/-- The eight numbers of `nb` are what they should be. -/
abbrev NbOk (m : ℕ) [NeZero m] (A B C : ℕ) : Prop := ∀ c e f, nb m A B C c e f < 2 ^ m ∧
  ∀ y : ZMod m, Nat.testBit (nb m A B C c e f) y.val = decide ((y, f) ≠ ((0 : ZMod m), e) ∧ red A B (0, e) (y, f) = c)

/-- Common neighbors of color `c` of `(0, b)` and `(x, e)`. -/
def common (m A B C : ℕ) (c b e : Bool) (x : ℕ) : ℕ :=
  pop m (nb m A B C c b false &&& rot m (nb m A B C c e false) x) +
  pop m (nb m A B C c b true &&& rot m (nb m A B C c e true) x)

theorem common_eq (A B C : ℕ) (hN : NbOk m A B C) (c b e : Bool) (x : ZMod m) :
    (univ.filter (fun z : ZMod m × Bool => z ≠ (0, b) ∧ z ≠ (x, e) ∧ red A B (0, b) z = c ∧ red A B (x, e) z = c)).card
      = common m A B C c b e x.val := by
  have key (f : Bool) (z : ZMod m) :
      ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧ red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) ↔
      Nat.testBit (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) z.val = true := by
    have s : (z - x).val = (z.val + (m - x.val)) % m := by
      rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, sub_eq_add_neg]
    have t := red_shift A B (-x) (x, e) (z, f)
    have e1 : shift (-x) (x, e) = (0, e) := by simp [shift]
    have e2 : shift (-x) (z, f) = (z - x, f) := by simp [shift, sub_eq_add_neg]
    rw [e1, e2] at t
    have u : ((z - x, f) ≠ ((0 : ZMod m), e)) ↔ ((z, f) ≠ (x, e)) := by simp [sub_eq_zero]
    rw [Nat.testBit_and, rot_bit (hN c e f).1 (ZMod.val_lt x) (ZMod.val_lt z), ← s, (hN c b f).2, (hN c e f).2, t]
    simp only [Bool.and_eq_true, decide_eq_true_eq, u]
    tauto
  have r (f : Bool) : (∑ z : ZMod m, if ((z, f) ≠ ((0 : ZMod m), b) ∧ (z, f) ≠ (x, e) ∧
      red A B (0, b) (z, f) = c ∧ red A B (x, e) (z, f) = c) then 1 else 0)
      = pop m (nb m A B C c b f &&& rot m (nb m A B C c e f) x.val) := by
    rw [pop_eq]
    refine sum_bij' (fun z _ => z.val) (fun z _ => (z : ZMod m)) (fun z _ => mem_range.2 (ZMod.val_lt z))
      (fun _ _ => mem_univ _) (fun z _ => ZMod.natCast_zmod_val z)
      (fun z hz => ZMod.val_cast_of_lt (mem_range.1 hz)) (fun z _ => ?_)
    simp only [key f z]
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, r, r, common, add_comm]

/-- Do all `k < m` satisfy `f`? -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec (f : ℕ → Bool) (m : ℕ) (h : allBelow f m = true) : ∀ k < m, f k = true := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    rw [allBelow, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with a | a
    · exact ih h.2 k a
    · rw [a]; exact h.1

/-- The edge from `(0, b)` to `(x, e)` is not the spine of a forbidden book. -/
def edgeOk (m A B C a n : ℕ) (b e : Bool) (x : ℕ) : Bool :=
  (Nat.beq x 0 && e == b) || bif Nat.testBit (nb m A B C true b e) x then Nat.blt (common m A B C true b e x) a
    else Nat.blt (common m A B C false b e x) n

def check (m A B C a n : ℕ) : Bool :=
  (allBelow (edgeOk m A B C a n false false) m && allBelow (edgeOk m A B C a n false true) m) &&
  (allBelow (edgeOk m A B C a n true false) m && allBelow (edgeOk m A B C a n true true) m)

theorem good_of_check (A B C a₀ n : ℕ) (hN : NbOk m A B C) (h : check m A B C a₀ n = true) :
    ∀ b q, Good m A B a₀ n b q := by
  intro b ⟨x, e⟩ hq
  have g : edgeOk m A B C a₀ n b e x.val = true := by
    simp only [check, Bool.and_eq_true] at h
    cases b <;> cases e
    · exact allBelow_spec _ m h.1.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.1.2 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.1 _ (ZMod.val_lt x)
    · exact allBelow_spec _ m h.2.2 _ (ZMod.val_lt x)
  have nz : (Nat.beq x.val 0 && e == b) = false := by
    rw [Bool.eq_false_iff]
    intro a
    rw [Bool.and_eq_true, beq_iff_eq] at a
    exact hq (Prod.ext ((ZMod.val_eq_zero x).1 (Nat.eq_of_beq_eq_true a.1)) a.2)
  have a : Nat.testBit (nb m A B C true b e) x.val = red A B (0, b) (x, e) := by
    rw [(hN true b e).2 x]
    cases r : red A B (0, b) (x, e) <;> simp [hq]
  rw [edgeOk, nz, Bool.false_or, a] at g
  constructor
  · intro r
    rw [r, cond_true] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
  · intro r
    rw [r, cond_false] at g
    have := Nat.le_of_ble_eq_true g
    rw [← common_eq A B C hN] at this
    exact this
end Lower

/-- The two-block coloring rules out every smaller number of vertices. -/
theorem least (m A B C a n N : ℕ) [NeZero m] (hN : N = 2 * m + 1) (hA : ∀ x : ZMod m, bit A (-x) = bit A x)
    (nb : NbOk m A B C) (hc : check m A B C a n = true) (M : ℕ) (hM : Forces a n (Fin M)) : N ≤ M := by
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  exact lower m A B a n hA (good_of_check A B C a n nb hc) (Forces.mono f hM)

/-- Difference 3: `4n - 5` is the least number of vertices that forces one of the books. -/
theorem exact3 (m A B C n : ℕ) [NeZero m] (hm : m + 3 = 2 * n) (sqf : ¬ IsSquare (n - 1))
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 3) n = true) :
    BookRamsey (n - 3) n (4 * n - 5) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper3 n (by rw [Fintype.card_fin]; omega) sqf, least m A B C (n - 3) n _ (by omega) hA nb hc⟩

/-- Difference 4: `4n - 7` is the least number of vertices that forces one of the books. -/
theorem exact4 (m A B C n : ℕ) [NeZero m] (hm : m + 4 = 2 * n) (n5 : 5 ≤ n) (en : Even n) (n70 : n ≠ 70)
    (hA : ∀ x : ZMod m, bit A (-x) = bit A x) (nb : NbOk m A B C) (hc : check m A B C (n - 4) n = true) :
    BookRamsey (n - 4) n (4 * n - 7) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact ⟨upper4 n (by rw [Fintype.card_fin]; omega) n5 en n70, least m A B C (n - 4) n _ (by omega) hA nb hc⟩

/-- A list of residues as a binary number: bit `x` is set iff `x` is in the list. -/
def ofList (l : List ℕ) : ℕ := l.foldl (fun t x => t ||| (1 <<< x)) 0


/-! ## The general upper bound (Rousseau and Sheehan, 1978) -/
section General
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `2(a+b)+2` vertices force one of the books as soon as `(b-a)² < 3(2(a+b)+1)`. -/
theorem upper_general (a b : ℕ) (hV : Fintype.card V = 2 * (a + b) + 2)
    (h : ((b:ℤ) - a) ^ 2 < 3 * (2 * (a + b) + 1)) : Forces a b V := by
  intro r hr
  by_contra! bad
  have hN : (Fintype.card V : ℤ) = 2 * (a + b) + 2 := by exact_mod_cast hV
  set k : ℤ := (b:ℤ) - a with hk
  have one (i j : V) : (if i = j then (0:ℤ) else 1) ≤ slack k r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]; simp
    have p := pages r hr i j ij
    have q := bad i j ij
    rw [if_neg ij]
    unfold slack
    rw [if_neg ij, s_symm hr j i]
    rw [hN] at p
    cases e : r i j
    · have t : s r i j = -1 := by simp [s, ij, e]
      have w : (bluePages r i j : ℤ) + 1 ≤ b := by exact_mod_cast q.2 e
      simp only [e, Bool.false_eq_true, ↓reduceIte] at p
      rw [t] at p ⊢
      linarith
    · have t : s r i j = 1 := by simp [s, ij, e]
      have w : (redPages r i j : ℤ) + 1 ≤ a := by exact_mod_cast q.1 e
      simp only [e, ↓reduceIte] at p
      rw [t] at p ⊢
      linarith
  have row (i : V) : (Fintype.card V : ℤ) - 1 ≤ ∑ j, slack k r i j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => one i j)
    have e (j : V) : (if i = j then (0:ℤ) else 1) = 1 - if i = j then 1 else 0 := by split_ifs <;> simp
    rw [sum_congr rfl fun j _ => e j, sum_sub_distrib]
    simp
  have pos (i : V) : 0 < (∑ j, slack k r i j) + (3 * (d r i * d r i) + 2 * k * d r i) := by
    have := row i
    rw [hN] at this
    nlinarith [sq_nonneg (3 * d r i + k)]
  have T := total k r hr
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have := sum_pos (fun i _ => pos i) ⟨v, mem_univ v⟩
  linarith

/-- For `k = b - a ≤ 2` every inequality is an equality: balanced degrees, and no missing page. -/
theorem rigid_small (n k : ℕ) (k2 : k ≤ 2) (hk : k ≤ n) (hV : Fintype.card V + 2 * k = 4 * n + 1)
    (r : V → V → Bool) (hr : ∀ i j, r i j = r j i)
    (bad : ∀ i j, i ≠ j → (r i j = true → redPages r i j < n - k) ∧ (r i j = false → bluePages r i j < n)) :
    (∀ i, d r i = 0) ∧ ∀ i j, G r i j = (if i = j then (Fintype.card V : ℤ) else 0) - 1 - 2 * k * s r i j := by
  have hN : (Fintype.card V : ℤ) = 4 * n - 2 * k + 1 := by omega
  have nn (i j : V) : 0 ≤ slack k r i j := by
    by_cases ij : i = j
    · subst j; rw [slack_diag]
    rw [slack_edge k n hN r hr i j ij]
    have b := bad i j ij
    cases e : r i j
    · have := b.2 e
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := b.1 e
      simp only [↓reduceIte]; omega
  have ev (i : V) := d_even r i (2 * n - k) (by rw [hN]; ring)
  have dd (i : V) : 0 ≤ 3 * (d r i * d r i) + 2 * k * d r i ∧ (3 * (d r i * d r i) + 2 * k * d r i = 0 → d r i = 0) := by
    obtain ⟨t, ht⟩ := ev i
    have k2' : (k:ℤ) ≤ 2 := by exact_mod_cast k2
    have k0 : (0:ℤ) ≤ k := by positivity
    rw [ht]
    rcases lt_trichotomy t 0 with a | a | a
    · have : t ≤ -1 := by omega
      have : 0 < (-t) * (-(3 * t + k)) := mul_pos (by omega) (by omega)
      constructor
      · nlinarith
      · intro; nlinarith
    · simp [a]
    · have : 0 < t * (3 * t + k) := mul_pos a (by omega)
      constructor
      · nlinarith
      · intro; nlinarith
  have S := (sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (sum_nonneg fun j _ => nn i j) (dd i).1)).1 (total k r hr)
  have rg (i : V) : d r i = 0 := (dd i).2 (by
    linarith [S i (mem_univ i), (dd i).1, sum_nonneg (s := univ) fun j _ => nn i j])
  have z (i j : V) : slack k r i j = 0 := by
    have a := S i (mem_univ i)
    rw [rg i] at a
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).1 (by linarith) j (mem_univ j)
  exact ⟨rg, fun i j => by rw [rows_of_slack k r hr z i j, rg i, rg j]; ring⟩

/-- **Upper bound, difference 1** (Rousseau and Sheehan). -/
theorem upper1 (n : ℕ) (n1 : 1 ≤ n) (hV : Fintype.card V + 1 = 4 * n) : Forces (n - 1) n V := by
  intro r hr
  by_contra! bad
  obtain ⟨rg, rows⟩ := rigid_small n 1 (by norm_num) n1 (by omega) r hr bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 1 := by omega
  obtain ⟨q, hq⟩ := border r hr 0 1 (4 * n - 1) hN rg (fun i j => by rw [rows i j, hN]; push_cast; ring) (by norm_num) (by omega)
  have : (2 * (n:ℤ) - 1) ^ 2 = 2 * (2 * ((q - 2 * n) ^ 2 * n)) := by linarith
  have o : Odd ((2 * (n:ℤ) - 1) ^ 2) := Odd.pow ⟨n - 1, by ring⟩
  rw [this] at o
  obtain ⟨t, ht⟩ := o
  omega

/-- **Upper bound, difference 2** (Dai and Lin): `n = 6` is the only exception. -/
theorem upper2 (n : ℕ) (n2 : 2 ≤ n) (n6 : n ≠ 6) (hV : Fintype.card V + 3 = 4 * n) : Forces (n - 2) n V := by
  intro r hr
  by_contra! bad
  obtain ⟨rg, rows⟩ := rigid_small n 2 le_rfl n2 (by omega) r hr bad
  have hN : (Fintype.card V : ℤ) = 4 * n - 3 := by omega
  obtain ⟨q, hq⟩ := border r hr 0 2 (4 * n - 3) hN rg (fun i j => by rw [rows i j, hN]; push_cast; ring) (by norm_num) (by omega)
  have e : (25:ℤ) = (4 * n + 1) * ((q - 2 * n + 1) ^ 2 - 4 * n + 9) := by linarith
  have dv : 4 * n + 1 ∣ 25 := by
    have : ((4 * n + 1 : ℕ) : ℤ) ∣ ((25 : ℕ) : ℤ) := ⟨(q - 2 * n + 1) ^ 2 - 4 * n + 9, by push_cast; exact e⟩
    exact_mod_cast this
  have le := Nat.le_of_dvd (by norm_num) dv
  have : n ≤ 6 := by omega
  interval_cases n <;> revert dv <;> first | decide | exact fun _ => n6 rfl
end General

/-! ## The mold: two complementary circles -/
section Mold
variable {m : ℕ} [NeZero m]

/-- Two circles of `m` points. Inside the first, the red distances are `A`; inside the second, the others;
    from the first to the second, the red steps are `B`. -/
def mold (A B : ZMod m → Bool) (p q : ZMod m × Bool) : Bool :=
  match p.2, q.2 with
  | false, false => A (q.1 - p.1)
  | false, true  => B (q.1 - p.1)
  | true,  false => B (p.1 - q.1)
  | true,  true  => !A (q.1 - p.1)

/-- `+1` on `A`, `-1` off `A`, `0` at the center. -/
def P0 (A : ZMod m → Bool) (x : ZMod m) : ℤ := if x = 0 then 0 else if A x then 1 else -1

/-- The value at the center: `r = 2|A| - m + 1`. -/
def center (A : ZMod m → Bool) : ℤ := ∑ x, P0 A x

/-- First word: `+1` on `A`, `-1` off `A`, and `r` at the center. -/
def wordP (A : ZMod m → Bool) (x : ZMod m) : ℤ := if x = 0 then center A else if A x then 1 else -1

/-- Second word: `+1` on `B`, `-1` off `B`. -/
def wordQ (B : ZMod m → Bool) (x : ZMod m) : ℤ := if B x then 1 else -1

/-- How much a word looks like itself turned by `j` places. -/
def corr (F : ZMod m → ℤ) (j : ZMod m) : ℤ := ∑ i, F i * F (i + j)

/-- No red `B_a` and no blue `B_b`. -/
def Avoids {V : Type} [Fintype V] [DecidableEq V] (a b : ℕ) (r : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (r x y = true → redPages r x y < a) ∧ (r x y = false → bluePages r x y < b)

omit [NeZero m] in
theorem mold_symm (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (p q : ZMod m × Bool) : mold A B p q = mold A B q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, e⟩ := q
  have h : A (c - a) = A (a - c) := by rw [← neg_sub, hA]
  cases b <;> cases e <;> simp [mold, h]

omit [NeZero m] in
theorem P0_neg (A : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (x : ZMod m) : P0 A (-x) = P0 A x := by
  simp [P0, hA]

section entries
variable (A B : ZMod m → Bool) (x y : ZMod m)
omit [NeZero m] in
theorem s_ff : s (mold A B) (x, false) (y, false) = P0 A (y - x) := by
  by_cases h : x = y
  · simp [s, P0, h]
  · simp [s, P0, h, mold, sub_eq_zero, Ne.symm h]
omit [NeZero m] in
theorem s_ft : s (mold A B) (x, false) (y, true) = wordQ B (y - x) := by simp [s, wordQ, mold]
omit [NeZero m] in
theorem s_tf : s (mold A B) (x, true) (y, false) = wordQ B (x - y) := by simp [s, wordQ, mold]
omit [NeZero m] in
theorem s_tt : s (mold A B) (x, true) (y, true) = -P0 A (y - x) := by
  by_cases h : x = y
  · simp [s, P0, h]
  · cases e : A (y - x) <;> simp [s, P0, h, mold, sub_eq_zero, Ne.symm h, e]
end entries

theorem sum_shift (F : ZMod m → ℤ) (x : ZMod m) : ∑ k, F (k - x) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.subRight x) F
theorem sum_flip (F : ZMod m → ℤ) (x : ZMod m) : ∑ k, F (x - k) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.subLeft x) F

theorem d_f (A B : ZMod m → Bool) (x : ZMod m) : d (mold A B) (x, false) = center A + ∑ k, wordQ B k := by
  unfold d
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, sum_add_distrib]
  rw [sum_shift, sum_shift, add_comm]; rfl
theorem d_t (A B : ZMod m → Bool) (x : ZMod m) : d (mold A B) (x, true) = -center A + ∑ k, wordQ B k := by
  unfold d
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_tf, s_tt, sum_add_distrib, sum_neg_distrib]
  rw [sum_shift, sum_flip]; rfl

theorem G_ff (A B : ZMod m → Bool) (x y : ZMod m) :
    G (mold A B) (x, false) (y, false) = corr (P0 A) (y - x) + corr (wordQ B) (y - x) := by
  unfold G corr
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
theorem G_tt (A B : ZMod m → Bool) (x y : ZMod m) :
    G (mold A B) (x, true) (y, true) = corr (P0 A) (y - x) + corr (wordQ B) (y - x) := by
  unfold G corr
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_tf, s_tt, sum_add_distrib, neg_mul_neg]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addRight y)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.coe_addRight]; rw [mul_comm]; congr 2 <;> ring
  · rw [← Equiv.sum_comp (Equiv.subLeft x)]
    exact sum_congr rfl fun k _ => by simp only [Equiv.subLeft_apply]; congr 2 <;> ring
theorem G_ft (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (x y : ZMod m) :
    G (mold A B) (x, false) (y, true) = 0 := by
  unfold G
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, s_ff, s_ft, s_tf, s_tt, sum_add_distrib]
  have e : ∑ k, wordQ B (k - x) * -P0 A (k - y) = -∑ k, P0 A (k - x) * wordQ B (y - k) := by
    rw [← sum_neg_distrib, ← Equiv.sum_comp (Equiv.subLeft (x + y))]
    refine sum_congr rfl fun k _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show x + y - k - x = y - k by ring, show x + y - k - y = -(k - x) by ring, P0_neg A hA]
    ring
  rw [e]; ring

/-- Putting `r` at the center only adds `2r` or `-2r`. -/
theorem corr_center (A : ZMod m → Bool) (hA : ∀ x, A (-x) = A x) (j : ZMod m) (hj : j ≠ 0) :
    corr (wordP A) j = corr (P0 A) j + 2 * center A * P0 A j := by
  have w (x : ZMod m) : wordP A x = P0 A x + if x = 0 then center A else 0 := by
    unfold wordP P0; split_ifs <;> simp
  have t (i : ZMod m) : wordP A i * wordP A (i + j) = P0 A i * P0 A (i + j)
      + (if i = 0 then center A * P0 A j else 0) + (if i = -j then center A * P0 A (-j) else 0) := by
    rw [w, w]
    by_cases a : i = 0
    · subst i; simp [hj, P0]
    by_cases b : i = -j
    · subst i; simp [hj, P0]
    have : i + j ≠ 0 := fun h => b (eq_neg_of_add_eq_zero_left h)
    simp [a, b, this]
  unfold corr
  rw [sum_congr rfl fun i _ => t i, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', P0_neg A hA]
  simp; ring

theorem sum_Q (B : ZMod m → Bool) (a b : ℕ) (hm : a + b = m) (hB : (univ.filter (fun x => B x = true)).card = a) :
    ∑ k, wordQ B k = (a:ℤ) - b := by
  have e (k : ZMod m) : wordQ B k = 2 * (if B k = true then 1 else 0) - 1 := by unfold wordQ; split_ifs <;> norm_num
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum]
  have : (∑ k, if B k = true then (1:ℤ) else 0) = a := by rw [← hB, card_filter]; push_cast; rfl
  rw [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← hm]
  push_cast; ring

/-- Inside a circle, the pages are the maximum plus a quarter of the sum of the two correlations. -/
theorem pages_inside (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a) (e : Bool) (x y : ZMod m) (h : x ≠ y) :
    4 * (if mold A B (x, e) (y, e) then (redPages (mold A B) (x, e) (y, e) : ℤ) - (a - 1)
      else bluePages (mold A B) (x, e) (y, e) - (b - 1)) = corr (wordP A) (y - x) + corr (wordQ B) (y - x) := by
  have hc : (Fintype.card (ZMod m × Bool) : ℤ) = 2 * (a + b) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, ← hm]; push_cast; ring
  have p := pages (mold A B) (mold_symm A B hA) (x, e) (y, e) (by simp [h])
  have Q := sum_Q B a b hm hB
  have yx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [corr_center A hA _ yx]
  rw [hc] at p
  cases e
  · rw [d_f, d_f, G_ff, Q, s_ff] at p
    cases u : A (y - x)
    · have r1 : mold A B (x, false) (y, false) = false := by simp [mold, u]
      have r2 : P0 A (y - x) = -1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [Bool.false_eq_true, ↓reduceIte] at p ⊢; linarith
    · have r1 : mold A B (x, false) (y, false) = true := by simp [mold, u]
      have r2 : P0 A (y - x) = 1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [↓reduceIte] at p ⊢; linarith
  · rw [d_t, d_t, G_tt, Q, s_tt] at p
    cases u : A (y - x)
    · have r1 : mold A B (x, true) (y, true) = true := by simp [mold, u]
      have r2 : P0 A (y - x) = -1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [↓reduceIte] at p ⊢; linarith
    · have r1 : mold A B (x, true) (y, true) = false := by simp [mold, u]
      have r2 : P0 A (y - x) = 1 := by simp [P0, yx, u]
      rw [r1, r2] at p; rw [r1, r2]
      simp only [Bool.false_eq_true, ↓reduceIte] at p ⊢; linarith

/-- **The rule.** The mold avoids both books iff the two words, together, never look like themselves when turned. -/
theorem rule (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a) :
    Avoids a b (mold A B) ↔ ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0 := by
  have hc : (Fintype.card (ZMod m × Bool) : ℤ) = 2 * (a + b) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, ← hm]; push_cast; ring
  have hs := mold_symm A B hA
  have pg (x y : ZMod m × Bool) (h : x ≠ y) := pages (mold A B) hs x y h
  have Q := sum_Q B a b hm hB
  have inside := pages_inside a b hm A B hA hB
  -- between the circles: always exactly the maximum
  have cross (x y : ZMod m) :
      (mold A B (x, false) (y, true) = true → (redPages (mold A B) (x, false) (y, true) : ℤ) = a - 1) ∧
      (mold A B (x, false) (y, true) = false → (bluePages (mold A B) (x, false) (y, true) : ℤ) = b - 1) := by
    have p := pg (x, false) (y, true) (by simp)
    rw [hc, d_f, d_t, G_ft A B hA, Q, s_ft] at p
    constructor <;> intro u <;> rw [u] at p <;> have v : B (y - x) = _ := u
    · simp only [wordQ, v, ↓reduceIte] at p; linarith
    · simp only [wordQ, v, Bool.false_eq_true, ↓reduceIte] at p; linarith
  constructor
  · intro h j hj
    have i := inside false 0 j (Ne.symm hj)
    have g := h (0, false) (j, false) (by simp [Ne.symm hj])
    rw [sub_zero] at i
    rw [← i]
    cases u : mold A B (0, false) (j, false)
    · have := g.2 u; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := g.1 u; simp only [↓reduceIte]; omega
  · rintro h ⟨x, e⟩ ⟨y, f⟩ hxy
    by_cases ef : e = f
    · subst f
      have ne : x ≠ y := fun h => hxy (by rw [h])
      have i := inside e x y ne
      have g := h (y - x) (sub_ne_zero.2 (Ne.symm ne))
      rw [← i] at g
      constructor <;> intro u <;> rw [u] at g
      · simp only [↓reduceIte] at g; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at g; omega
    · have sym (c : Bool) (u v : ZMod m × Bool) : pagesOf c (mold A B) u v = pagesOf c (mold A B) v u := by
        unfold pagesOf; congr 1; ext z; simp only [mem_filter, mem_univ, true_and]; tauto
      cases e <;> cases f
      · exact absurd rfl ef
      · have c := cross x y
        exact ⟨fun u => by have := c.1 u; omega, fun u => by have := c.2 u; omega⟩
      · have c := cross y x
        have e1 : redPages (mold A B) (x, true) (y, false) = redPages (mold A B) (y, false) (x, true) := sym true _ _
        have e2 : bluePages (mold A B) (x, true) (y, false) = bluePages (mold A B) (y, false) (x, true) := sym false _ _
        rw [hs, e1, e2]
        exact ⟨fun u => by have := c.1 u; omega, fun u => by have := c.2 u; omega⟩
      · exact absurd rfl ef

theorem corr_sum (F : ZMod m → ℤ) : ∑ j, corr F j = (∑ i, F i) ^ 2 := by
  unfold corr
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ => congrArg (F i * ·) (Equiv.sum_comp (Equiv.addLeft i) F)

/-- **The budget.** The correlations off the center add up to `d² + 3r² - (2(a+b) - 1)`. -/
theorem budget (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool)
    (hB : (univ.filter (fun x => B x = true)).card = a) :
    ∑ j ∈ univ.erase 0, (corr (wordP A) j + corr (wordQ B) j)
      = ((b:ℤ) - a) ^ 2 + 3 * center A ^ 2 - (2 * (a + b) - 1) := by
  have all : ∑ j, (corr (wordP A) j + corr (wordQ B) j) = (2 * center A) ^ 2 + ((a:ℤ) - b) ^ 2 := by
    rw [sum_add_distrib, corr_sum, corr_sum, sum_Q B a b hm hB]
    congr 2
    have w (x : ZMod m) : wordP A x = P0 A x + if x = 0 then center A else 0 := by
      unfold wordP P0; split_ifs <;> simp
    rw [sum_congr rfl fun x _ => w x, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    change center A + center A = _; ring
  have mm : ((m:ℕ):ℤ) = a + b := by rw [← hm]; push_cast; ring
  have z1 : corr (wordP A) 0 = center A ^ 2 + (a + b - 1) := by
    unfold corr
    have w (x : ZMod m) : wordP A x * wordP A (x + 0) = 1 + if x = 0 then center A ^ 2 - 1 else 0 := by
      rw [add_zero]; unfold wordP; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => w x, sum_add_distrib, sum_ite_eq']
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ, ↓reduceIte, mm]; ring
  have z2 : corr (wordQ B) 0 = a + b := by
    unfold corr
    have w (x : ZMod m) : wordQ B x * wordQ B (x + 0) = 1 := by rw [add_zero]; unfold wordQ; split_ifs <;> ring
    rw [sum_congr rfl fun x _ => w x]
    simp [ZMod.card, mm]
  have := add_sum_erase univ (fun j => corr (wordP A) j + corr (wordQ B) j) (mem_univ (0 : ZMod m))
  rw [all] at this
  simp only [z1, z2] at this
  linarith

/-- **The parabola.** -/
theorem parabola (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) :
    ((b:ℤ) - a) ^ 2 + 3 * center A ^ 2 ≤ 2 * (a + b) - 1 := by
  have := budget a b hm A B hB
  have := sum_nonpos (s := univ.erase (0 : ZMod m)) fun j hj => h j (ne_of_mem_erase hj)
  linarith

/-- The mold gives the lower bound `2(a+b) + 1`. -/
theorem lower_mold (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) (M : ℕ) (hM : Forces a b (Fin M)) : 2 * (a + b) + 1 ≤ M := by
  by_contra lt
  have c : Fintype.card (Fin M) ≤ Fintype.card (ZMod m × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le c
  obtain ⟨x, y, hxy, hb⟩ := hM.mono f (mold A B) (mold_symm A B hA)
  have g := (rule a b hm A B hA hB).2 h x y hxy
  rcases hb with ⟨e, l⟩ | ⟨e, l⟩
  · exact absurd (g.1 e) (not_lt.2 l)
  · exact absurd (g.2 e) (not_lt.2 l)

/-- **General theorem, part 1.** One solution of the rule pins `R(B_a, B_b)` to two consecutive values,
    for all `a` and `b`. -/
theorem general (a b : ℕ) (hm : a + b = m) (A B : ZMod m → Bool) (hA : ∀ x, A (-x) = A x)
    (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) :
    BookRamsey a b (2 * (a + b) + 1) ∨ BookRamsey a b (2 * (a + b) + 2) := by
  have lo := lower_mold a b hm A B hA hB h
  have up : Forces a b (Fin (2 * (a + b) + 2)) := by
    refine upper_general a b (Fintype.card_fin _) ?_
    have := parabola a b hm A B hB h
    nlinarith [sq_nonneg (center A)]
  by_cases f : Forces a b (Fin (2 * (a + b) + 1))
  · exact Or.inl ⟨f, fun M hM => lo M hM⟩
  · refine Or.inr ⟨up, fun M hM => ?_⟩
    have l := lo M hM
    rcases Nat.lt_or_ge M (2 * (a + b) + 2) with c | c
    · have : M = 2 * (a + b) + 1 := by omega
      subst this; exact absurd hM f
    · exact c
end Mold

/-! ## No symmetric conference matrix -/
section Conference
open Matrix
/-- A symmetric matrix of order `4k + 2` over a field whose kernel is its own image forces `-1` to be a square. -/
theorem neg_one_square {F : Type} [Field F] {V : Type} [Fintype V] [DecidableEq V] (C : Matrix V V F)
    (sym : ∀ i j, C i j = C j i) (k : ℕ) (hV : Fintype.card V = 4 * k + 2)
    (ker : ∀ x : V → F, C *ᵥ x = 0 ↔ ∃ y, x = C *ᵥ y) : IsSquare (-1 : F) := by
  -- C² = 0
  have CC (i j : V) : ∑ v, C i v * C j v = 0 := by
    have h := congrFun ((ker (C *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩) i
    rw [mulVec_single_one] at h
    simp only [mulVec, dotProduct, col_apply, Pi.zero_apply] at h
    rw [← h]
    exact sum_congr rfl fun v _ => by rw [sym j v]
  -- the rank is 2k + 1
  have rk : C.rank = 2 * k + 1 := by
    have e : LinearMap.range C.mulVecLin = LinearMap.ker C.mulVecLin := by
      ext x
      rw [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply, ker]
      simp only [mulVecLin_apply, eq_comm]
    have h := C.mulVecLin.finrank_range_add_finrank_ker
    rw [← e, Module.finrank_fintype_fun_eq_card, hV] at h
    have : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega
  -- independent rows `a` that span all rows
  obtain ⟨κ, a, inj, spn, ind⟩ := exists_linearIndependent' F (fun i : V => C i)
  haveI : Finite κ := Finite.of_injective a inj
  haveI : Fintype κ := Fintype.ofFinite κ
  haveI : DecidableEq κ := Classical.decEq κ
  have cκ : Fintype.card κ = 2 * k + 1 := by
    rw [← finrank_span_eq_card ind, spn, ← rk, rank_eq_finrank_span_row]
    rfl
  -- the other half of the indices
  let A := Equiv.ofInjective a inj
  have cc : Fintype.card κ = Fintype.card ((Set.range a)ᶜ : Set V) := by
    rw [Fintype.card_compl_set, hV, ← Fintype.card_congr A, cκ]; omega
  let B := Fintype.equivOfCardEq cc
  have split (g : V → F) : ∑ v, g v = ∑ i, g (a i) + ∑ i, g (B i) := by
    rw [← (Equiv.Set.sumCompl (Set.range a)).sum_comp g, Fintype.sum_sum_type, ← A.sum_comp, ← B.sum_comp]
    rfl
  let P : Matrix κ κ F := fun i j => C (a i) (a j)
  let Q : Matrix κ κ F := fun i j => C (a i) (B j)
  have PQ : P * Pᵀ = -(Q * Qᵀ) := by
    ext i j
    rw [neg_apply, mul_apply, mul_apply, eq_neg_iff_add_eq_zero, ← CC (a i) (a j), split]
    rfl
  -- the principal block is nonsingular
  have dP : P.det ≠ 0 := by
    intro h
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 h
    apply x0
    let φ : (V → F) →ₗ[F] F := ∑ i, x i • LinearMap.proj (a i)
    have φa (w : V → F) : φ w = ∑ i, x i * w (a i) := by simp [φ]
    have z (v : V) : φ (C v) = 0 := by
      have m : C v ∈ Submodule.span F (Set.range ((fun i : V => C i) ∘ a)) := by
        rw [spn]; exact Submodule.subset_span ⟨v, rfl⟩
      have l : Submodule.span F (Set.range ((fun i : V => C i) ∘ a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have := congrFun hx j
        simp only [vecMul, dotProduct, Pi.zero_apply] at this
        rw [SetLike.mem_coe, LinearMap.mem_ker, φa, ← this]
        exact sum_congr rfl fun i _ => by rw [Function.comp, sym (a j) (a i)]
      exact l m
    have s0 : ∑ i, x i • ((fun i : V => C i) ∘ a) i = 0 := by
      ext v
      rw [Finset.sum_apply, Pi.zero_apply, ← z v, φa]
      exact sum_congr rfl fun i _ => by simp [sym v (a i)]
    ext i
    exact Fintype.linearIndependent_iff.1 ind x s0 i
  have d := congrArg det PQ
  rw [det_mul, det_transpose, det_neg, det_mul, det_transpose, cκ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at d
  have dQ : Q.det ≠ 0 := by
    intro h; rw [h] at d; simp at d; exact dP d
  refine ⟨P.det / Q.det, ?_⟩
  field_simp
  linear_combination -d

/-- An integral symmetric matrix `C` of order `4k + 2` with `C² = N`: no prime `p ≡ 3 (mod 4)` divides `N` exactly once. -/
theorem no_conference {V : Type} [Fintype V] [DecidableEq V] (C : Matrix V V ℤ) (sym : ∀ i j, C i j = C j i)
    (k : ℕ) (hV : Fintype.card V = 4 * k + 2) (N : ℤ) (sq : ∀ x : V → ℤ, C *ᵥ (C *ᵥ x) = N • x)
    (p : ℕ) (pp : p.Prime) (p3 : p % 4 = 3) (q : ℤ) (hN : N = p * q) (hq : ¬ (p : ℤ) ∣ q) : False := by
  haveI : Fact p.Prime := ⟨pp⟩
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
  let D : Matrix V V (ZMod p) := fun i j => (C i j : ZMod p)
  have cast (z : V → ℤ) : D *ᵥ (fun v => (z v : ZMod p)) = fun v => ((C *ᵥ z) v : ZMod p) := by
    ext v; simp [D, mulVec, dotProduct]
  have lift (x : V → ZMod p) : ∃ z : V → ℤ, x = fun v => (z v : ZMod p) :=
    ⟨fun v => (ZMod.intCast_surjective (x v)).choose, funext fun v => (ZMod.intCast_surjective (x v)).choose_spec.symm⟩
  have q0 : (q : ZMod p) ≠ 0 := fun h => hq ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).1 h)
  refine (ZMod.exists_sq_eq_neg_one_iff.1 (neg_one_square D (fun i j => by simp only [D, sym i j]) k hV fun x => ?_)) p3
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := lift x
    rw [cast] at h
    have dv (v : V) : ∃ y : ℤ, (C *ᵥ z) v = p * y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun h v)
    choose y hy using dv
    have e : C *ᵥ y = q • z := by
      have h1 : C *ᵥ z = (p : ℤ) • y := by ext v; rw [hy v]; rfl
      have h2 := sq z
      rw [h1, mulVec_smul, hN, SemigroupAction.mul_smul] at h2
      exact smul_right_injective _ p0 h2
    refine ⟨(q : ZMod p)⁻¹ • fun v => (y v : ZMod p), ?_⟩
    rw [mulVec_smul, cast, e]
    ext v
    simp [q0]
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := lift y
    rw [cast, cast, sq, hN]
    ext v
    simp
end Conference

/-! ## Difference 0, and the exact value -/
section Equal
variable {V : Type} [Fintype V] [DecidableEq V]
open Matrix

/-- The signed matrix with a row and a column of ones and a zero corner. -/
def framed (r : V → V → Bool) : Matrix (Option V) (Option V) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some i, some j => s r i j

/-- **Upper bound, difference 0** (Rousseau and Sheehan): a coloring of `4n + 1` points without the books would be
    a conference graph, and `4n + 1` would be a sum of two squares. -/
theorem upper0 (n p q : ℕ) (pp : p.Prime) (p3 : p % 4 = 3) (hp : 4 * n + 1 = p * q) (hq : ¬ p ∣ q)
    (hV : Fintype.card V = 4 * n + 1) : Forces n n V := by
  intro r hr
  by_contra! bad
  obtain ⟨zero, rows⟩ := rigid_small n 0 (by norm_num) (Nat.zero_le _) (by omega) r hr bad
  have sym (i j : Option V) : framed r i j = framed r j i := by
    cases i <;> cases j <;> simp [framed, s_symm hr]
  have CC : framed r * framed r = (4 * n + 1 : ℤ) • (1 : Matrix (Option V) (Option V) ℤ) := by
    ext i j
    rw [mul_apply, Fintype.sum_option, smul_apply, one_apply]
    have z (i : V) : ∑ k, s r i k = 0 := zero i
    have z' (j : V) : ∑ k, s r k j = 0 := by rw [← zero j]; exact sum_congr rfl fun k _ => s_symm hr k j
    have g (i j : V) : ∑ k, s r i k * s r k j = (if i = j then (4 * n + 1 : ℤ) else 0) - 1 := by
      have := rows i j
      rw [hV] at this
      unfold G at this
      rw [sum_congr rfl fun k _ => by rw [s_symm hr k j], this]; push_cast; ring
    cases i with
    | none => cases j with
      | none => simp [framed, hV]
      | some j => simp [framed, z']
    | some i => cases j with
      | none => simp [framed, z]
      | some j =>
        simp only [framed, g i j, Option.some.injEq, smul_eq_mul]
        split_ifs <;> ring
  refine no_conference (framed r) sym n (by rw [Fintype.card_option, hV]) (4 * n + 1) (fun x => ?_)
    p pp p3 q (by exact_mod_cast hp) (by exact_mod_cast hq)
  rw [mulVec_mulVec, CC, smul_mulVec, one_mulVec]
end Equal

/-- When the upper bound `2(a+b) + 1` is a theorem, by the difference `b - a`. -/
def Closed (a b : ℕ) : Prop :=
  (a = b ∧ ∃ p q : ℕ, p.Prime ∧ p % 4 = 3 ∧ 4 * b + 1 = p * q ∧ ¬ p ∣ q) ∨
  a + 1 = b ∨ (a + 2 = b ∧ b ≠ 6) ∨ (a + 3 = b ∧ ¬ IsSquare (b - 1)) ∨ (a + 4 = b ∧ Even b ∧ b ≠ 70)

theorem upper_closed (a b : ℕ) (ha : 1 ≤ a) (h : Closed a b) : Forces a b (Fin (2 * (a + b) + 1)) := by
  rcases h with ⟨e, p, q, pp, p3, hp, hq⟩ | e | ⟨e, h6⟩ | ⟨e, sq⟩ | ⟨e, ev, h70⟩
  · subst e; exact upper0 a p q pp p3 hp hq (by rw [Fintype.card_fin]; ring)
  · obtain rfl : a = b - 1 := by omega
    exact upper1 b (by omega) (by rw [Fintype.card_fin]; omega)
  · obtain rfl : a = b - 2 := by omega
    exact upper2 b (by omega) h6 (by rw [Fintype.card_fin]; omega)
  · obtain rfl : a = b - 3 := by omega
    exact upper3 b (by rw [Fintype.card_fin]; omega) sq
  · obtain rfl : a = b - 4 := by omega
    exact upper4 b (by rw [Fintype.card_fin]; omega) (by omega) ev h70

/-- **General theorem, part 2.** For differences 0 to 4, one solution of the rule gives the exact value:
    twice the sum of the books, plus one. -/
theorem general_exact {m : ℕ} [NeZero m] (a b : ℕ) (ha : 1 ≤ a) (hm : a + b = m) (A B : ZMod m → Bool)
    (hA : ∀ x, A (-x) = A x) (hB : (univ.filter (fun x => B x = true)).card = a)
    (h : ∀ j ≠ 0, corr (wordP A) j + corr (wordQ B) j ≤ 0) (c : Closed a b) :
    BookRamsey a b (2 * (a + b) + 1) :=
  ⟨upper_closed a b ha c, fun M hM => lower_mold a b hm A B hA hB h M hM⟩

end BookTheorem
-- ../EQUIVALENCIA_V1/Ternaria.lean
/- TK-2404 · S1N · Juan Luis Linares Oyarzún · Codex · 2026-12-28
   Secuencias con un hueco y una sola posición por pareja opuesta. -/
open Finset
namespace Libro
variable {G : Type} [AddCommGroup G] [Fintype G]

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

def Corr (v : G → ℤ) (j : G) : ℤ := ∑ i, v i * v (i+j)
def Sym (a : G → ℤ) : Prop := ∀ i, a (-i) = a i
lemma sum_corr (v : G → ℤ) : ∑ j, Corr v j = (∑ i, v i)^2 := by
  unfold Corr
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
lemma corr_neg (v : G → ℤ) (j : G) : Corr v (-j) = Corr v j := by
  refine Fintype.sum_equiv (Equiv.addRight (-j)) _ _ fun i => ?_
  change v i * v (i + -j) = v (i + -j) * v (i + -j + j)
  rw [neg_add_cancel_right, mul_comm]
end Libro
namespace Libro.Inversa
open Finset
variable {m : ℕ} [NeZero m] {A B : ZMod m → ℤ}
def Binaria (A : ZMod m → ℤ) := ∀ i, A i = 0 ∨ A i = 1
end Libro.Inversa
namespace Libro.Solapes
abbrev F (m : ℕ) := ZMod m → ℤ
end Libro.Solapes
