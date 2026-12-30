import Familia
import Ocho
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gemelos BookTheorem
variable {p h : ℕ} [Fact (Nat.Prime p)] {N Y : Solapes.F p}
local notation "K" => ZMod p
lemma dosCopias (b : Datos h N Y) :
    D (2*h) (R N Y)=fromBlocks (C N) 0 0 (C N) := by
  ext i j
  rw [defAp,Z,identidad b]
  rcases i with i|i <;> rcases j with j|j
  · change _ - Kdiag h N i j=C N i j
    rw [diagAp b.reg,cAp]
    simp only [Sum.inl.injEq]
    split <;> ring
  · simp only [reduceCtorEq,if_false,zero_add,marca,fromBlocks_apply₁₂,smul_apply,smul_eq_mul,J,of_apply,zero_apply,mul_one,sub_self]
  · simp only [reduceCtorEq,if_false,zero_add,marca,fromBlocks_apply₂₁,smul_apply,smul_eq_mul,J,of_apply,zero_apply,mul_one,sub_self]
  · change _ - Kdiag h N i j=C N i j
    rw [diagAp b.reg,cAp]
    simp only [Sum.inr.injEq]
    split <;> ring

theorem parModelo (b : Datos h N Y) :
    Pareja h (D (2*h) (R N Y)) := by
  have v : W (h:ℤ) (D (2*h) (R N Y))=
      fromBlocks ((h:ℤ) • J p) 0 0 ((h:ℤ) • J p) := by
    rw [dosCopias b,W,Z,fromBlocks_multiply,fromBlocks_add]
    simp only [zero_mul,mul_zero,add_zero,zero_add,cuadrado b.reg,smul_add]
    apply sub_eq_iff_eq_add.mpr
    rw [← fromBlocks_one (l:=K) (m:=K),fromBlocks_smul,
      fromBlocks_add,smul_zero,zero_add,add_comm ((h:ℤ) • J p)]
  have t := b.tam
  refine ⟨Sum.isRight,?_,?_,?_⟩
  · intro i
    have a : ((univ.filter fun j : V p => i.isRight=j.isRight).card:ℤ)=
        ∑ j : V p,if i.isRight=j.isRight then (1:ℤ) else 0 := by
      rw [← sum_filter]; simp
    rw [a,Fintype.sum_sum_type]
    cases i <;> simp [ZMod.card,t]
  · intro i j
    rw [dosCopias b]
    cases i <;> cases j <;> simp
  · intro i j
    rw [v]
    cases i <;> cases j <;> simp [J]

theorem sinParticionPrevia (b : Datos h N Y) {T : Grande p} (g : Simple T)
    (c : (∀ k : ℕ,k≤10 → (R N Y ^ k).trace=(T^k).trace) ∨
      (T.det=0 ∧ ∀ k : ℕ,k≤8 → (R N Y ^ k).trace=(T^k).trace)) :
    Pareja h (D (2*h) T) ∧ Exacto (2*(h:ℤ)) T ∧
    Avoids (2*h) (2*h+1) (color T) ∧ BookRamsey (2*h) (2*h+1) (2*p+1) := by
  have t := b.tam
  have l := b.grande
  have o : (Fintype.card (V p):ℤ)=8*(h:ℤ)+2 := by rw [tamV]; omega
  obtain ⟨s,e⟩ := modelo b
  have d : Exacto (2*h) T ∧ Pareja h (D (2*h) T) := by
    rcases c with z|⟨v,z⟩
    · exact transporte s g (by omega) o e (parModelo b) z
    · exact transporteOcho s g (by omega) o e (parModelo b) v z
  refine ⟨d.2,d.1,?_⟩
  rw [show 2*p+1=4*(2*h)+3 by omega]
  apply critico (by omega) (by omega) g
  exact (caracteriza (by omega) g).mpr (by simpa using d.1)

theorem espectroCompleto (b : Datos h N Y) {T : Grande p} (g : Simple T)
    (c : T.charpoly=(R N Y).charpoly) :
    Pareja h (D (2*h) T) ∧ Exacto (2*(h:ℤ)) T ∧
    Avoids (2*h) (2*h+1) (color T) ∧ BookRamsey (2*h) (2*h+1) (2*p+1) :=
  sinParticionPrevia b g (.inl fun i _ => momentos (modelo b).1 g c.symm i)

end Libro.Huella
#print axioms Libro.Huella.parModelo
#print axioms Libro.Huella.sinParticionPrevia
#print axioms Libro.Huella.espectroCompleto
