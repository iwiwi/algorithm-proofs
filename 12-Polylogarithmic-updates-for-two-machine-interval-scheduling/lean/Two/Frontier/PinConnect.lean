module
public import Two.Frontier.PinsRun

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Agenda Change

variable {I : Type} {D : Context I} {P : I → Int} {s r : I → List Job} {d e : I → Agenda}
  {H k n a m : I → Nat} {t : I → Token}

def Pin.connect (v : Pin δ D P H d s t) (q : Spot δ D P r)
    (w : Word δ D (fun i => k i))
    (clock : ∀ i, Next (H i) (d i) (e i) (k i))
    (b : ∀ i, 0<(d i).arrive (t i).width (k i) (a i))
    (c : ∀ i, n i ≤ a i) (f : ∀ i, n i=0 → r i=s i) (wide : ∀ i, a i=0 ∨ H i≤a i)
    (g : ∀ i, 2*H i ≤ m i)
    (saved : Fast δ D (fun i => pins (e i)
      ((t i).edit (P i) (d i) (k i) (a i) (n i) (r i))))
    (post : Fast δ D (fun i => Machine.mail ((t i).tape (P i) (d i))
      (((t i).edit (P i) (d i) (k i) (a i) (n i) (r i)).tape (P i) (e i))
      ((t i).events (P i) (n i)) (k i))) :
    Connection δ 2 D m P H (fun _ => 1) (fun _ => 0) d e k (fun i => (t i).tape (P i) (d i))
      (fun i => ((t i).edit (P i) (d i) (k i) (a i) (n i) (r i)).tape (P i) (e i))
      (fun i => (t i).events (P i) (n i)) := by
  have l (i : I) := (clock i).stop
  have u := v.len.mono l
  have b₁ : Pin δ D P H e r (fun i => (t i).edit (P i) (d i) (k i) (a i) (n i) (r i)) := by
    refine ⟨v.per,v.large,fun i => (clock i).live,
      fun i => (v.live i).update (v.per.pos i) (clock i) (c i) (f i) (wide i),
      fun i => (v.tiny i).update (clock i) _ _ _ _,q.legal,q.count,
      (u.add (.const D 1)).mono (fun i => Nat.le_of_eq (clock i).len),
      w.succ.eq ?_,saved⟩
    intro i
    simp only [Token.edit,(clock i).count,ite_eq_right (Nat.ne_of_gt (b i)),(clock i).len]
  refine ⟨v.column,b₁.column,w,clock,fun i => by have := g i; have := (v.large i).pos; omega,
    post,?_,?_⟩
  · intro i
    exact ((v.live i).alter (v.per.pos i) (clock i) (v.legal i).valid (v.count i) (c i)
      (r i)).sound
  intro i
  apply affordable.fixed (r:=2) (fun j h => payment (r i) h)
  have l : k i+1 ≤ H i := by rw [←(clock i).len]; exact (clock i).live.short
  have := g i; omega

def Connection.nil (p : Period δ D P)
    (w : Word δ D (fun i => k i)) (clock : ∀ i, Next (H i) (d i) (e i) (k i))
    (u : Poly D (fun i => (d i).len)) (g : ∀ i, 1 ≤ m i)
    (z : Fast δ D (fun i => mail Ribbon.nil Ribbon.nil (fun _ => Notice.quiet) (k i))) :
    Connection δ 2 D m P H (fun _ => 1) (fun _ => 0) d e k (fun _ => Ribbon.nil)
      (fun _ => Ribbon.nil) (fun _ _ => Notice.quiet) := by
  have y := u.mono (fun i => (clock i).stop)
  have a : Poly D (fun i => (e i).len) :=
    (y.add (.const D 1)).mono (fun i => Nat.le_of_eq (clock i).len)
  exact ⟨⟨p,u,Poly.const D 1,fun i => Ribbon.vacant (p.pos i) ..,
      fun _ _ _ _ => unitVisible _ _⟩,
    ⟨p,a,Poly.const D 1,fun i => Ribbon.vacant (p.pos i) ..,
      fun _ _ _ _ => unitVisible _ _⟩,w,clock,g,
    z,fun _ _ _ => Notice.still (Face.pure _),
    fun _ => affordable.fixed (r:=0) (fun _ _ => Nat.le_of_eq (unchangedFee _))
      (by rw [Nat.mul_zero]; exact Nat.zero_le _)⟩

end Two.Machine
