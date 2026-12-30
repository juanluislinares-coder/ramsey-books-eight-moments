import UnicidadCruce
import FamiliaTotal
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}


variable {g : ZMod p}
lemma noFijo (b : Gemela h N X) : X (-1)≠X 1 := by
  intro eq
  have a := b.sesgo 1
  rw [if_neg one_ne_zero] at a
  omega

theorem fuerza (b : Gemela h N X) (ng : g≠0) (k : orderOf g=4*h) :
    (∀ i,X (g^2*i)=X (-i)) ∧ Odd h := by
  have l := b.grande
  have menos := menosBase l k
  have u (i : K) (f : ∀ i,X (g^2*i)=X i) (j : ℕ) : X ((g^2)^j*i)=X i := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,f,ih]
  have y : ∀ i,X (g^2*i)=X (-i) := by
    rcases dobleGiro b g ng with r|r
    · have w := u 1 (fun i => congrFun r i) h
      rw [← pow_mul,menos,mul_one] at w
      exact (noFijo b w).elim
    · exact fun i => congrFun r i
  refine ⟨y,?_⟩
  rcases Nat.even_or_odd h with ⟨d,e⟩|t
  · have v (j : ℕ) (i : K) : X ((g^2)^(j+j)*i)=X i := by
      induction j generalizing i with
      | zero => simp
      | succ j ih =>
        rw [show j+1+(j+1)=j+j+1+1 by omega,pow_succ',mul_assoc,y,
          pow_succ',mul_assoc,← mul_neg,y,neg_neg,ih]
    have w := v d 1
    rw [← e,← pow_mul,menos,mul_one] at w
    exact (noFijo b w).elim
  · exact t

theorem necesario (b : Gemela h N X) : ∃ x : ℕ,p=x^2+4 := by
  obtain ⟨g,ng,f,k⟩ := raizBase b.tam
  obtain ⟨u,o⟩ := fuerza b ng k
  have c : Ciclo h g := ⟨b.tam,b.grande,o,ng,f,k⟩
  let W : F p := fun i => X i-X (-i)
  have a : ParSignos g W (fun i => W (g*i)) := by
    refine ⟨by simp [W],?_,?_,fun _ => rfl,?_⟩
    · intro i n
      have d := b.sesgo i
      rw [if_neg n] at d
      dsimp only [W]
      rcases b.bin i with z|z <;> omega
    · intro i;simp [W]
    · intro i
      change W (g*(g*i))= -W i
      rw [← mul_assoc,← sq]
      simp only [W,← mul_neg,u,neg_neg]
      ring
  have w : unos W=X := by
    funext i
    by_cases n : i=0
    · simp [n,unos,W,b.cero]
    have d := b.sesgo i
    rw [if_neg n] at d
    unfold unos W
    rcases b.bin i with z|z <;> split <;> omega
  obtain ⟨t,_⟩ := circulo c a
  rw [a.traduce 1 one_ne_zero,w,b.igual,b.reg.forma _ one_ne_zero] at t
  have r : (p:ℤ)=4*h+1 := by exact_mod_cast b.tam
  have y : (4*((h:ℤ)-N 1)-(p:ℤ)+2+1)^2=4 := by
    rcases b.reg.bin 1 with z|z <;> rw [r,z] <;> ring
  rw [y] at t
  refine ⟨(par W (fun i => W (g*i)) 1).natAbs,?_⟩
  zify
  rw [sq_abs]
  exact t

/-- Criterio de existencia dentro de la familia de cruces transversales. -/
theorem siYSoloSi (p : ℕ) [Fact (Nat.Prime p)] (hp : 13≤p) :
    (∃ N X : F p, ParCritico (p/4) N X) ↔ ∃ x : ℕ,p=x^2+4 := by
  constructor
  · rintro ⟨N,X,b⟩
    exact necesario b.filas
  · rintro ⟨x,hx⟩
    exact familia p x hp hx

end Libro.Gemelos
#print axioms Libro.Gemelos.fuerza
#print axioms Libro.Gemelos.necesario
#print axioms Libro.Gemelos.siYSoloSi
