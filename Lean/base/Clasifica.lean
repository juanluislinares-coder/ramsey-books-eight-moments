import Reciproco
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
open Matrix
variable {N X : F p}

variable {Y : F p}

lemma escala (b : Gemela h N X) (a : K) (n : a≠0) :
    Gemela h (giraPor a N) (giraPor a X) := by
  refine ⟨b.tam,b.grande,RegGiro b.reg _ n,fun _ => b.bin _,?_,?_,?_⟩
  · rw [← b.peso]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a n) _ _ fun _ => rfl
  · intro i
    rw [giraPor,giraPor,mul_neg,b.sesgo]
    by_cases z : i=0
    · simp [z]
    · rw [if_neg (mul_ne_zero n z),if_neg z]
  · funext i
    rw [corrGiro _ n,corrGiro _ n,b.igual]

lemma invertida (b : Gemela h N X) : Gemela h N (refleja X) := by
  have r := escala b (-1) (neg_ne_zero.mpr one_ne_zero)
  rwa [show giraPor (-1) N=N from funext fun i => by simp [giraPor,b.reg.sim],
    show giraPor (-1) X=refleja X from funext fun i => by simp [giraPor,refleja]] at r

lemma otraClase (b : Gemela h N X) : ∃ Y, Gemela h (alt N) Y := by
  obtain ⟨g,ng,f,k⟩ := raizBase b.tam
  have distinto : giraPor g N≠N := by
    intro e
    have d (i : K) : N (g*i)=N i := congrFun e i
    have v (i : K) (n : i≠0) : N i=N 1 := by
      obtain ⟨m,rfl⟩ := f i n
      clear n
      induction m with
      | zero => rw [pow_zero]
      | succ m ih => rw [pow_succ',d,ih]
    have r := fuera N _ v
    rw [b.reg.suma,b.reg.origen] at r
    have t := b.tam
    have l := b.grande
    rcases b.reg.bin 1 with z|z <;> rw [z] at r <;> omega
  have eq := (paleyUnico b.reg (RegGiro b.reg g ng)).resolve_left distinto
  have u := escala b g ng
  rw [eq] at u
  exact ⟨_,u⟩

lemma corresponde (b : Gemela h N X) (r : Regular h Y) : ∃ Z, Gemela h Y Z := by
  rcases paleyUnico b.reg r with e|e
  · exact ⟨X,e.symm ▸ b⟩
  · rw [e]
    exact otraClase b

lemma isoReflejo (b : Gemela h N X) :
    ∃ e : V p ≃ V p, ∀ i j, R N X (e i) (e j)=R N (refleja X) i j := by
  refine ⟨Equiv.sumCongr (Equiv.neg K) (Equiv.neg K),?_⟩
  rintro (i|i) (j|j)
  · change alt N (-j - -i)=alt N (j-i)
    rw [show -j - -i= -(j-i) by abel,(opuesta b.tam b.reg).sim]
  · change X (-j - -i)=X (-(j-i))
    rw [show -j - -i= -(j-i) by abel]
  · change X (-i - -j)=X (-(i-j))
    rw [show -i - -j= -(i-j) by abel]
  · change N (-j - -i)=N (j-i)
    rw [show -j - -i= -(j-i) by abel,b.reg.sim]

/-- Entradas del problema inverso. No se dan ni las autocorrelaciones ni el peso. -/
def Admisible (h : ℕ) (N Y : F p) : Prop :=
  Binaria Y ∧ (∀ i,Y i+Y (-i)=1-(if i=0 then 1 else 0)) ∧
    ∀ j,j≠0 → deficit h N Y j=N j

theorem desdeMargen (r : Regular h N) (t : p=4*h+1) (l : 3≤h) :
    Admisible h N Y ↔ Gemela h N Y := by
  constructor
  · rintro ⟨d,s,m⟩
    have u := peso Y s
    have v : ∑ i,Y i=2*(h:ℤ) := by omega
    refine ⟨t,l,r,d,v,s,?_⟩
    funext j
    by_cases n : j=0
    · rw [n,cero _ d,cero _ r.bin,v,r.suma]
    have a := m j n
    rw [deficit,(opuesta t r).forma _ n] at a
    rw [r.forma _ n]
    omega
  · intro b
    exact ⟨b.bin,b.sesgo,fun j n => ((universal b).perfil j n).2⟩

theorem realizable (r : Regular h N) (t : p=4*h+1) (l : 3≤h) :
    (∃ Y, Admisible h N Y) ↔ ∃ x : ℕ,p=x^2+4 := by
  constructor
  · rintro ⟨Y,a⟩
    exact necesario ((desdeMargen r t l).mp a)
  · rintro ⟨x,hx⟩
    obtain ⟨A,B,q⟩ := familia p x (by omega) hx
    have d : Gemela h A B := by rw [show h=p/4 by omega];exact q.filas
    obtain ⟨Y,b⟩ := corresponde d r
    exact ⟨Y,(desdeMargen r t l).mpr b⟩

/-- Para un bloque N fijo se cuentan los cruces que toman una posición de cada par. -/
theorem clasificacion (r : Regular h N) (t : p=4*h+1) (l : 3≤h) :
    (∃ x : ℕ,p=x^2+4) ↔
    ∃ X : F p, X≠refleja X ∧ (∀ Y, Admisible h N Y ↔ Y=X ∨ Y=refleja X) ∧
      ParCritico h N X ∧ ParCritico h N (refleja X) ∧
      ∃ e : V p ≃ V p, ∀ i j, R N X (e i) (e j)=R N (refleja X) i j := by
  constructor
  · intro hx
    obtain ⟨X,y⟩ := (realizable r t l).mpr hx
    have b := (desdeMargen r t l).mp y
    refine ⟨X,?_,?_,universal b,universal (invertida b),isoReflejo b⟩
    · intro eq
      exact noFijo b (congrFun eq 1).symm
    · intro Y
      rw [desdeMargen r t l]
      refine ⟨unico b,?_⟩
      rintro (rfl|rfl)
      · exact b
      · exact invertida b
  · rintro ⟨X,_,_,a,_⟩
    exact necesario a.filas

end Libro.Gemelos
#print axioms Libro.Gemelos.realizable
#print axioms Libro.Gemelos.clasificacion
