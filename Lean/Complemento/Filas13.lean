import Modelo
namespace Libro.Gemelos
open Solapes Inversa
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def n13 (i : ZMod 13) : ℤ :=
  if i.val ∈ [2,5,6,7,8,11] then 1 else 0
def x13 (i : ZMod 13) : ℤ :=
  if i.val ∈ [1,2,3,5,6,9] then 1 else 0

theorem filas13 : Gemela 3 n13 x13 := by
  refine ⟨rfl, le_rfl, ⟨?_,rfl,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · unfold Binaria; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Binaria; decide +kernel
  · decide +kernel
  · decide +kernel
  · funext i; revert i; decide +kernel

theorem ejemplo13 : ParCritico 3 n13 x13 ∧
    momento n13 1=momento x13 1 ∧ momento n13 2=momento x13 2 ∧
    momento n13 3=0 ∧ momento x13 3=1 :=
  ⟨universal filas13, by decide +kernel⟩

end Libro.Gemelos
#print axioms Libro.Gemelos.filas13
#print axioms Libro.Gemelos.ejemplo13

namespace Libro.Gemelos
open Solapes
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Reordering the blocks and multiplying indices by two sends the
    (Q,Q,N) presentation to (Q,N,N) on the degree-twelve side. -/
def q13 (i : ZMod 13) : ℤ :=
  if i.val ∈ [1,3,4,9,10,12] then 1 else 0
def perm13 : V 13 ≃ V 13 :=
  let f := Equiv.mulLeft₀ (2:ZMod 13) (by decide)
  (Equiv.sumComm _ _).trans (Equiv.sumCongr f f)

theorem cambio13 :
    ∀ i j, R n13 q13 (perm13 i) (perm13 j) = R n13 n13 i j := by
  rintro (i|i) (j|j) <;> revert i j <;> decide +kernel

end Libro.Gemelos
#print axioms Libro.Gemelos.cambio13
