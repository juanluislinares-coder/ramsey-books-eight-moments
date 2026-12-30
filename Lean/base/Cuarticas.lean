import Energia
namespace Libro.Gemelos
open Finset Solapes Inversa
variable {p h : ℕ} [Fact (Nat.Prime p)]
local notation "K" => ZMod p
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {g : ZMod p} {W Z : F p}

def alt (B : F p) (i : K) := 1-B i-(if i=0 then 1 else 0)
def unos (W : F p) (i : K) : ℤ := if W i=1 then 1 else 0

lemma sumaTraslada (X : F p) (a : K) : ∑ i,X (i+a) = ∑ i,X i :=
  Fintype.sum_equiv (Equiv.addRight _) _ _ (fun _ => rfl)

lemma quita (X Y : F p) (e : ℤ) (defi : ∀ i,Y i=X i+(if i=0 then e else 0))
    {j : K} (nz : j≠0) : Corr Y j=Corr X j+e*X j+e*X (-j) := by
  have f (i : K) : Y i*Y (i+j)=X i*X (i+j)+(if i=0 then e*X j else 0)+
      (if i= -j then e*X (-j) else 0) := by
    simp only [defi,← eq_neg_iff_add_eq_zero]
    by_cases a : i=0
    · simp [a,nz];ring
    by_cases b : i= -j
    · simp [b,nz]; ring
    · simp [a,b]
  simp only [Corr,f,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

lemma afin (B : F p) (d b : ℤ) (j : K) : Corr (fun i => d*B i+b) j =
    d^2*Corr B j+2*d*b*(∑ i,B i)+p*b^2 := by
  have f (i : K) : (d*B i+b)*(d*B (i+j)+b) =
      d^2*(B i*B (i+j))+d*b*B i+d*b*B (i+j)+b^2 := by ring
  simp only [Corr,f,sum_add_distrib,← mul_sum,sumaTraslada,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]
  ring

lemma alterna (B : F p) (w : 2*(∑ i,B i)=(p:ℤ)-1) (j : K) (nj : j≠0) :
    Corr (alt B) j=Corr B j+B j+B (-j)-1 := by
  rw [quita (fun i => (-1)*B i+1) _ (-1) (by intro i;unfold alt;split <;>ring) nj,afin]
  linarith

lemma ParSignos.toma (a : ParSignos g W Z) (i : K) :
    unos W i+unos W (-i)=1-(if i=0 then 1 else 0) := by
  by_cases z : i=0
  · simp [z,unos,a.cero]
  · rcases a.signo i z with e|e <;> simp [unos,a.impar,e,z]

lemma ParSignos.traduce (a : ParSignos g W Z) (j : K) (nj : j≠0) :
    Corr W j=4*Corr (unos W) j-(p:ℤ)+2 := by
  have f (i : K) : W i=2*unos W i+(-1)+(if i=0 then 1 else 0) := by
    by_cases z : i=0
    · simp [z,unos,a.cero]
    · rcases a.signo i z with e|e <;> norm_num [unos,e,z]
  have e := a.toma j
  rw [if_neg nj] at e
  have z := peso _ a.toma
  rw [quita _ _ _ f nj,afin]
  linarith

lemma dosNiveles (c : Ciclo h g) (a : ParSignos g W Z) {x : ℤ} (xp : (p:ℤ)=x^2+4) :
    (Corr W 1+1=2 ∨ Corr W 1+1= -2) ∧
    ∀ j : K, j≠0 → Corr (unos W) j+Corr (unos W) (g*j) = 2*(h:ℤ)-1 := by
  have t : (p:ℤ)=4*h+1 := by exact_mod_cast c.tam
  obtain ⟨eq,s⟩ := circulo c a
  constructor
  · refine dosCuadrados xp eq ?_
    rw [a.traduce _ one_ne_zero]
    omega
  · intro j hj
    have u := s j hj
    rw [← (acciones a c.nz j).1,a.traduce _ hj,a.traduce _ (mul_ne_zero c.nz hj)] at u
    linarith

structure Regular (h : ℕ) (B : F p) : Prop where
  bin : Binaria B
  origen : B 0=0
  sim : ∀ i,B (-i)=B i
  suma : ∑ i,B i=2*(h:ℤ)
  forma : ∀ j,j≠0 → Corr B j=(h:ℤ)-B j

theorem opuesta {N : F p} (t : p=4*h+1) (r : Regular h N) : Regular h (alt N) := by
  have l : (p:ℤ)=4*h+1 := by exact_mod_cast t
  refine ⟨?_,by simp [alt,r.origen],fun i => by simp [alt,r.sim],?_,?_⟩
  · intro i
    by_cases z : i=0
    · simp [alt,z,r.origen]
    · rcases r.bin i with f|f <;> simp [alt,f,z]
  · simp [alt,sum_sub_distrib,ZMod.card,r.suma];omega
  · intro j nj
    rw [alterna N (by rw [r.suma];omega) _ nj,r.forma _ nj,r.sim,alt,if_neg nj]
    ring

theorem paley (c : Ciclo h g) (N : F p) (b : Binaria N) (z : N 0=0)
    (s : ∀ i,N (-i)=N i) (a : ∀ i,i≠0 → N i+N (g*i)=1) :
    Regular h N := by
  have t : (p:ℤ)=4*h+1 := by exact_mod_cast c.tam
  have u (i : K) : N (g*i)=alt N i := by
    by_cases e : i=0
    · simp [e,alt,z]
    · rw [alt,if_neg e];have := a i e;omega
  have v : ∑ i,alt N i=∑ i,N i :=
    Fintype.sum_equiv (Equiv.mulLeft₀ g c.nz) _ _ fun i => (u i).symm
  simp [alt,sum_sub_distrib,ZMod.card] at v
  have w : ∑ i,N i=2*(h:ℤ) := by omega
  refine ⟨b,z,s,w,?_⟩
  have d (j : K) : Corr N (g*j)+N (g*j)=Corr N j+N j := by
    by_cases e : j=0
    · simp [e]
    have f : Corr (alt N) j=Corr N (g*j) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ g c.nz) _ _ fun i => ?_
      change _=N (g*i)*N (g*i+g*j)
      rw [← mul_add,u,u]
    rw [← f,alterna N (by omega) _ e,s]
    linarith [a j e]
  have eq := uniforme c (fun j => Corr N j+N j) d
  have total := fuera _ _ eq
  dsimp only at total
  rw [sum_add_distrib,sum_corr,w,cero _ b,w,z,t] at total
  have h0 : (0:ℤ)<h := by have := c.grande;omega
  have l : Corr N 1+N 1=(h:ℤ) := by
    apply mul_left_cancel₀ h0.ne'
    linarith
  intro j nj
  linarith [eq j nj]

structure Gemela (h : ℕ) (N X : F p) : Prop where
  tam : p=4*h+1
  grande : 3≤h
  reg : Regular h N
  bin : Binaria X
  peso : ∑ i,X i=2*(h:ℤ)
  sesgo : ∀ i,X i+X (-i)=1-(if i=0 then 1 else 0)
  igual : Corr X=Corr N

structure Clases (g : K) (N X : F p) : Prop where
  gira : ∀ i,N (g^2*i)=N i
  cuartos : ∀ n : ℕ,X (g^n)=(if n%4<2 then 1 else 0)

theorem construyeClases (c : Ciclo h g) {x : ℤ} (xp : (p:ℤ)=x^2+4) :
    ∃ N X : F p, Gemela h N X ∧ Clases g N X := by
  obtain ⟨W,w,b,m,e,k⟩ := signos c
  let Z := fun i => W (g*i)
  have a : ParSignos g W Z := ⟨w,b,e,fun _ => rfl,m⟩
  obtain ⟨u,d⟩ := dosNiveles c a xp
  let X := unos W
  let N := fun j : K => if j=0 then (0:ℤ) else (h:ℤ)-Corr X j
  have nz : N 0=0 := by simp [N]
  have s (j : K) : N (-j)=N j := by simp [N,corr_neg]
  have f (j : K) (nj : j≠0) : N j+N (g*j)=1 := by
    simp only [N,if_neg nj,if_neg (mul_ne_zero c.nz nj)]
    change (h:ℤ)-Corr (unos W) j+(h-Corr (unos W) (g*j))=1
    linarith [d j nj]
  have l : (p:ℤ)=4*h+1 := by exact_mod_cast c.tam
  have n1 : N 1=0 ∨ N 1=1 := by
    simp only [N,if_neg one_ne_zero,X]
    rw [a.traduce _ one_ne_zero] at u
    omega
  have nb : Binaria N := by
    intro i
    by_cases ii : i=0
    · simp [ii,nz]
    obtain ⟨n,rfl⟩ := c.genera i ii
    clear ii
    induction n with
    | zero => simpa using n1
    | succ n ih =>
      have j := f _ (pow_ne_zero n c.nz)
      rw [pow_succ']
      omega
  have r := paley c N nb nz s f
  have xb : Binaria X := by intro i;unfold X unos;split <;> simp
  have xs : ∑ i,X i=2*(h:ℤ) := by have y := peso X a.toma;omega
  refine ⟨N,X,?_,?_⟩
  case refine_2 =>
    constructor
    · intro i
      by_cases z : i=0
      · simp [z]
      rw [sq,mul_assoc]
      linarith [f i z,f _ (mul_ne_zero c.nz z)]
    · intro n
      simp only [X,unos,k]
      split <;> norm_num
  refine ⟨c.tam,c.grande,r,xb,xs,a.toma,?_⟩
  funext j
  by_cases j0 : j=0
  · rw [j0,cero X xb,cero _ nb,xs,r.suma]
  · rw [r.forma j j0]
    simp [N,j0]

theorem construye (c : Ciclo h g) {x : ℤ} (xp : (p:ℤ)=x^2+4) :
    ∃ N X : F p, Gemela h N X := by
  obtain ⟨N,X,r,_⟩ := construyeClases c xp
  exact ⟨N,X,r⟩

end Libro.Gemelos
#print axioms Libro.Gemelos.construye
#print axioms Libro.Gemelos.opuesta
