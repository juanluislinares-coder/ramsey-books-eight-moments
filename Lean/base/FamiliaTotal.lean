import PrimerMomento
import LibrosGeneral
import EspectroGeneral
import NoIsos

namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

open BookTheorem

/-- El déficit por distancia no nula respecto del límite de páginas. -/
def deficit (h : ℕ) (N X : F p) (j : K) : ℤ :=
  2*(h:ℤ)-(Corr (alt N) j+Corr X j+alt N j)

/-- La pareja completa, con isomorfismo entendido sobre todos los vértices. -/
structure ParCritico (h : ℕ) (N X : F p) : Prop where
  filas : Gemela h N X
  vertices : Fintype.card (V p)=2*p
  simple₁ : Grafo (R N N)
  simple₂ : Grafo (R N X)
  regular₁ : ∀ i, ∑ j,R N N i j=4*(h:ℤ)
  regular₂ : ∀ i, ∑ j,R N X i j=4*(h:ℤ)
  perfil : ∀ j, j≠0 → deficit h N N j=N j ∧ deficit h N X j=N j
  matriz : R N N*R N N+R N N=R N X*R N X+R N X
  espectro : (sobreQ p (R N N)).charpoly=(sobreQ p (R N X)).charpoly
  noIso : ¬Iso N X
  evita₁ : Avoids (2*h) (2*h+1) (color (R N N))
  evita₂ : Avoids (2*h) (2*h+1) (color (R N X))
  critico : BookRamsey (2*h) (2*h+1) (2*p+1)

theorem universal (b : Gemela h N X) : ParCritico h N X := by
  refine ⟨b,tamV _,b.base.grafo,b.nueva.grafo,gradoTotal b.base,gradoTotal b.nueva,?_,
    mismoMargen b,cospectrales b.nueva,distintos b,evita b.base,evita b.nueva,exacto b.nueva⟩
  intro j n
  simp only [deficit,margen b.base j n,margen b.nueva j n,sub_sub_cancel,and_self]

lemma parametros {x : ℕ} (hp : 13≤p) (hx : p=x^2+4) :
    p=4*(p/4)+1 ∧ 3≤p/4 ∧ Odd (p/4) := by
  obtain ⟨k,hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have o : x%2=1 := by
    by_contra z
    have u : x^2%2=0 := by rw [Nat.pow_mod,show x%2=0 by omega]
    omega
  have v : x^2%8=1 := by
    rw [Nat.pow_mod]
    have a : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
    rcases a with r|r|r|r <;> rw [r]
  exact ⟨by omega,by omega,⟨p/8,by omega⟩⟩

/-- No se suponen conocidas las filas, sus cuentas ni los valores de Ramsey. -/
theorem familia (p x : ℕ) [Fact (Nat.Prime p)] (hp : 13≤p) (hx : p=x^2+4) :
    ∃ N X : F p, ParCritico (p/4) N X := by
  obtain ⟨t,d,o⟩ := parametros hp hx
  obtain ⟨g,c⟩ := generador t d o
  obtain ⟨N,X,b⟩ := construye c (x:=(x:ℤ)) (by exact_mod_cast hx)
  exact ⟨N,X,universal b⟩

/-- La diferencia de momentos se calcula sobre las mismas filas de la pareja crítica. -/
theorem familiaCompleta (p x : ℕ) [Fact (Nat.Prime p)] (hp : 13≤p) (hx : p=x^2+4) :
    ∃ (g : ZMod p) (N X : F p), Ciclo (p/4) g ∧ Clases g N X ∧
      ParCritico (p/4) N X ∧ Separacion (p/4) g N X := by
  obtain ⟨t,d,o⟩ := parametros hp hx
  obtain ⟨g,c⟩ := generador t d o
  obtain ⟨N,X,b,r⟩ := construyeClases c (x:=(x:ℤ)) (by exact_mod_cast hx)
  exact ⟨g,N,X,c,r,universal b,separa b c r⟩

end Libro.Gemelos
#print axioms Libro.Gemelos.familiaCompleta
#print axioms Libro.Gemelos.universal
#print axioms Libro.Gemelos.familia
