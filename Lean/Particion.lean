import EnergiaD
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {A B : M ι} {h : ℤ}

/-- D is the disjoint union of two conference graphs. On each side
    D²+D = h(I+J), and there are no edges between sides. -/
def Pareja (h : ℤ) (A : M ι) : Prop :=
  ∃ lado : ι → Bool,
    (∀ i, ((univ.filter fun j => lado i=lado j).card:ℤ)=4*h+1) ∧
    (∀ i j,A i j=1 → lado i=lado j) ∧
    ∀ i j,W h A i j=if lado i=lado j then h else 0

lemma filas (s : Simple A) (r : Reg (2*h) A) (l : liso h A) (i j : ι) :
    W h A i j=if W h A i=W h A j then h else 0 := by
  by_cases e : W h A i=W h A j
  · rw [if_pos e,e,wap,s.diagonal,r j,if_pos rfl]; ring
  have n : i≠j := by intro c; exact e (c ▸ rfl)
  have a := (s.bin i j).resolve_right fun t => e (l i j t)
  have b : (A*A) i j=0 := by
    rw [mul_apply]
    refine sum_eq_zero fun t _ => ?_
    rcases s.bin i t with k|k
    · rw [k,zero_mul]
    rcases s.bin t j with w|w
    · rw [w,mul_zero]
    exact (e ((l i t k).trans (l t j w))).elim
  rw [if_neg e,wap,if_neg n,Z,add_apply,a,b];ring

def clase (h : ℤ) (A : M ι) (i : ι) := univ.filter fun j => W h A i=W h A j

lemma tamClase (s : Simple A) (r : Reg (2*h) A) (l : liso h A)
    (p : 0<h) (i : ι) : ((clase h A i).card:ℤ) = 4*h+1 := by
  have u : (∑ j,W h A i j)=(2*h)^2+2*h-h := by
    simp only [wap,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,
      mul_one]
    exact congrArg (· - h) (r.Zgrado i)
  have v : (∑ j,W h A i j)=((clase h A i).card:ℤ)*h := by
    simp only [filas s r l,← sum_filter,sum_const,nsmul_eq_mul,clase]
  apply mul_right_cancel₀ (ne_of_gt p)
  rw [←v,u];ring

theorem particion (s : Simple A) (r : Reg (2*h) A) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2) : energia h A=0 ↔ Pareja h A := by
  rw [criterioDos s r]
  constructor
  · intro l
    obtain ⟨x⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let lado (i : ι) := decide (W h A x=W h A i)
    have u (i : ι) (hi : W h A x≠W h A i) :
        clase h A i=univ.filter (fun j => ¬W h A x=W h A j) := by
      apply eq_of_subset_of_card_le
      · intro j hj
        have e := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,fun q => hi (q.trans e.symm)⟩
      · have g := card_filter_add_card_filter_not (s:=univ) (fun j => W h A x=W h A j)
        have a := tamClase s r l p x
        have b := tamClase s r l p i
        rw [card_univ] at g
        unfold clase at a b ⊢
        omega
    have f (i j : ι) : lado i=lado j ↔ W h A i=W h A j := by
      constructor
      · intro v
        by_cases a : W h A x=W h A i
        · have b : W h A x=W h A j := of_decide_eq_true (v.symm.trans (decide_eq_true a))
          exact a.symm.trans b
        · have b : W h A x≠W h A j := of_decide_eq_false (v.symm.trans (decide_eq_false a))
          have z : j ∈ clase h A i := by
            rw [u i a]
            exact mem_filter.mpr ⟨mem_univ _,b⟩
          exact (mem_filter.mp z).2
      · intro v
        simp only [lado,v]
    refine ⟨lado,?_,fun i j a => (f i j).mpr (l i j a),fun i j => ?_⟩
    · intro i
      simp only [f]
      exact tamClase s r l p i
    · simp only [f,filas s r l]
  · rintro ⟨lado,_,edge,w⟩ i j a
    funext k
    rw [w,w,edge i j a]

theorem transporte (a : Simple A) (b : Simple B) (p : 0<h)
    (ord : (Fintype.card ι:ℤ)=8*h+2)
    (e : Exacto (2*h) A) (w : Pareja h (D (2*h) A))
    (same : ∀ t : ℕ, t≤10 → (A^t).trace=(B^t).trace) :
    Exacto (2*h) B ∧ Pareja h (D (2*h) B) := by
  have l : 0<2*h := by omega
  have y : coste (2*h) A=coste (2*h) B := by
    rw [coste,coste,same 2 (by omega),same 3 (by omega),same 4 (by omega)]
  have f := (caracteriza l b).mp (y.symm.trans ((caracteriza l a).mpr e))
  have o : (Fintype.card ι:ℤ)=4*(2*h)+2 := by omega
  obtain ⟨sa,ra⟩ := deficit a e o
  obtain ⟨sb,rb⟩ := deficit b f o
  refine ⟨f,(particion sb rb p ord).mp ?_⟩
  have d := (particion sa ra p ord).mpr w
  have eq : ∀ t : ℕ,t≤5 → (D (2*h) A^t).trace=(D (2*h) B^t).trace :=
    fun t z => by simpa using levanta a b e f o same 0 t (by omega)
  exact (energiaIgual h eq).symm.trans d

end Libro.Huella
#print axioms Libro.Huella.particion
#print axioms Libro.Huella.transporte
