import CierreOcho
import Entera
namespace Libro.Orden
open Finset Matrix Huella Ocho
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : M ι} {h : ℕ}

def Realiza (h : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : M V) (s : Simple G),
    Fintype.card V=8*h+2 ∧ Espectro s h

structure Conf (h : ℕ) (A : M ι) : Prop where
  n : Fintype.card ι=4*h+1
  s : Simple A
  r : Reg (2*h) A
  z : Z A=(h:ℤ) • (1+uno ι)

def Existe (h : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : M V), Conf h G


theorem extraer (ph : 0<h) (R : Realiza h) : Existe h := by
  obtain ⟨V,f,d,G,s,n,w⟩ := R
  have t (i : ℕ) : T G i=obj h i := (sumaEig s i).trans (w (pot i))
  obtain ⟨_,a,_⟩ := primeros s ph n (fun i _ _ => t i)
  obtain ⟨l,card,sep,bl⟩ := (octavo s ph n (fun i _ _ => t i)).mp (t 8)
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let P := fun i => l x = l i
  letI : DecidablePred P := fun i => inferInstanceAs (Decidable (l x=l i))
  let B : M (Subtype P) := (grafo G h).submatrix Subtype.val Subtype.val
  have sm : Simple B := ⟨fun i j => a.bin _ _, fun i j => a.sim _ _,fun i => a.diag _⟩
  have eq : Z B=(h:ℤ) • (1+uno (Subtype P)) := by
    ext i j
    have prod : (B*B) i j=(grafo G h * grafo G h) i.val j.val := by
      rw [mul_apply,mul_apply,←Fintype.sum_subtype_add_sum_subtype P]
      have zero : ∀ k : {x // ¬P x}, grafo G h i.val k.val = 0 := by
        intro k
        exact (a.bin _ _).resolve_right (fun e => k.property (i.property.trans (sep _ _ e)))
      simp only [zero,zero_mul,sum_const_zero,add_zero]
      rfl
    have b := bl i.val j.val
    rw [wap,if_pos (i.property.symm.trans j.property)] at b
    simp only [Z,add_apply,prod,smul_apply,smul_eq_mul,one_apply,uno,of_apply]
    change (grafo G h*grafo G h) i.val j.val + grafo G h i.val j.val = _
    unfold Z at b
    rw [add_apply] at b
    by_cases e : i=j
    · subst j; simp only [↓reduceIte] at b ⊢; linarith
    · rw [if_neg e]
      rw [if_neg (fun v => e (Subtype.ext v))] at b
      linarith
  refine ⟨Subtype P, inferInstance, inferInstance, B, ?_, sm, ?_, eq⟩
  · rw [Fintype.card_subtype]
    exact_mod_cast card x
  · intro i
    rw [←sm.diagonal,eq]
    simp [smul_apply,uno];ring

end
end Libro.Orden
#print axioms Libro.Orden.extraer
