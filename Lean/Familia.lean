import Modelo
import Criticos
import Espectral
namespace Libro.Huella
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open BookTheorem
variable {A B : M ι} {m : ℕ}

theorem transferencia (pos : 1≤m) (ord : Fintype.card ι=4*m+2)
    (a : Simple A) (b : Simple B) (e : Exacto m A) (h : coste m B=coste m A) :
    Exacto m B ∧ Avoids m (m+1) (color B) ∧ BookRamsey m (m+1) (4*m+3) := by
  have l : 0 < (m:ℤ) := by omega
  have v := h.trans ((caracteriza l a).mpr e)
  exact ⟨(caracteriza l b).mp v,critico pos ord b v⟩

open Gemelos
variable {p h : ℕ} [Fact (Nat.Prime p)] {N Y : Solapes.F p}

lemma modelo (b : Datos h N Y) : Simple (R N Y) ∧ Exacto (2*(h:ℤ)) (R N Y) := by
  refine ⟨⟨b.grafo.bin,b.grafo.sim,b.grafo.diag⟩,fun i => ?_,?_⟩
  · rw [grado,gradoTotal b]; ring
  intro i j n
  rw [Z,identidad b]
  rcases i with i|i <;> rcases j with j|j
  · change Kdiag h N i j=_ ∨ Kdiag h N i j=_
    rw [diagAp b.reg,if_neg (by simpa using n : i≠j)]
    rcases b.reg.bin (j-i) with a|a <;> omega
  · left; change 2*(h:ℤ)*1=_; ring
  · left; change 2*(h:ℤ)*1=_; ring
  · change Kdiag h N i j=_ ∨ Kdiag h N i j=_
    rw [diagAp b.reg,if_neg (by simpa using n : i≠j)]
    rcases b.reg.bin (j-i) with a|a <;> omega

theorem todaLaClase (b : Datos h N Y) {T : Grande p} (g : Simple T)
    (c : T.charpoly=(R N Y).charpoly) :
    Exacto (2*(h:ℤ)) T ∧ Avoids (2*h) (2*h+1) (color T) ∧
    BookRamsey (2*h) (2*h+1) (2*p+1) := by
  have l := b.grande
  have t := b.tam
  obtain ⟨a,e⟩ := modelo b
  have k : Fintype.card (V p) = 4*(2*h)+2 := by rw [tamV];omega
  have z := transferencia (m:=2*h) (by omega) k a g (by simpa using e)
    (mismoCoste g a c _)
  rw [show 2*p+1=4*(2*h)+3 by omega]
  simpa using z

end Libro.Huella
#print axioms Libro.Huella.transferencia
#print axioms Libro.Huella.todaLaClase
