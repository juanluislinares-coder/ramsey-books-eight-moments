import Clasifica
namespace Libro.Gemelos
open Solapes

def Instancia (p : ℕ) [Fact (Nat.Prime p)] :=
  ∃ (g : ZMod p) (N X : F p), Ciclo (p/4) g ∧ Clases g N X ∧
      ParCritico (p/4) N X ∧ Separacion (p/4) g N X

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem caso13 : Instancia 13 := familiaCompleta 13 3 (by decide) (by decide)
#print axioms caso13

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
theorem caso29 : Instancia 29 := familiaCompleta 29 5 (by decide) (by decide)
#print axioms caso29

local instance : Fact (Nat.Prime 53) := ⟨by norm_num⟩
theorem caso53 : Instancia 53 := familiaCompleta 53 7 (by decide) (by decide)
#print axioms caso53

local instance : Fact (Nat.Prime 173) := ⟨by norm_num⟩
theorem caso173 : Instancia 173 := familiaCompleta 173 13 (by decide) (by decide)
#print axioms caso173

local instance : Fact (Nat.Prime 229) := ⟨by norm_num⟩
theorem caso229 : Instancia 229 := familiaCompleta 229 15 (by decide) (by decide)
#print axioms caso229

local instance : Fact (Nat.Prime 293) := ⟨by norm_num⟩
theorem caso293 : Instancia 293 := familiaCompleta 293 17 (by decide) (by decide)
#print axioms caso293

local instance : Fact (Nat.Prime 733) := ⟨by norm_num⟩
theorem caso733 : Instancia 733 := familiaCompleta 733 27 (by decide) (by decide)
#print axioms caso733

local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
theorem excluye37 : ¬∃ N X : F 37,Gemela 9 N X := by
  rintro ⟨N,X,b⟩
  obtain ⟨x,v⟩ := necesario b
  by_cases k : x≤5
  · nlinarith
  · nlinarith
#print axioms excluye37

end Libro.Gemelos
