module
public import Two.Frontier.Trinity

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Change

structure Interrogate (δ : Nat) (D : Context I) (P : I → Int) (a : I → Triple) where
  first : Fibre δ D P (fun i => (a i).duo.f)
  last : Fibre δ D P (fun i => (a i).duo.d)
  extra : Fibre δ D P (fun i => (a i).mark)

structure Answer (δ : Nat) (D : Context I) (a : I → Triple) (x : I → Int) where
  lo : Word δ D (fun i => (a i).duo.f (x i))
  hi : Word δ D (fun i => (a i).duo.d (x i))
  mark : Word δ D (fun i => (a i).mark (x i))

structure Limited (D : Context I) (P : I → Int) (a : I → Triple) where
  ok : ∀ i, (a i).Ok (P i)
  bounded : Σ' B : I → Int, Short D B ×' ∀ i, (a i).Range (B i)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {a b : I → Triple} {P x : I → Int} {d : I → Two.Window}

def Interrogate.lo (v : Interrogate δ D P a) :
    Query δ D (fun i => (a i).duo.f) := v.first.forward

def Interrogate.hi (v : Interrogate δ D P a) :
    Query δ D (fun i => (a i).duo.d) := v.last.forward

def Interrogate.mark (v : Interrogate δ D P a) :
    Query δ D (fun i => (a i).mark) := v.extra.forward

def Interrogate.atCtx (v : Interrogate δ D P a) (r : Access E D e) :
    Interrogate δ E (fun j => P (e j)) (fun j => a (e j)) :=
  ⟨v.first.atCtx r,v.last.atCtx r,v.extra.atCtx r⟩

def Interrogate.raiseTo (v : Interrogate δ D P a) (j : Nat)
    (le : δ ≤ j := by decide) : Interrogate j D P a :=
  ⟨v.first.raiseTo j le,v.last.raiseTo j le,v.extra.raiseTo j le⟩

def Interrogate.product (v : Interrogate δ D P a) (w : Interrogate δ D P b)
    (hp : ∀ i, 0<P i) : Interrogate δ D P (fun i => (a i).followed (b i)) :=
  by
    have l := v.first.compose hp w.first
    have r := (v.last.compose hp w.first).maximum hp (v.first.compose hp w.last)
    have t := v.extra.compose hp w.extra
    exact ⟨l,r,t⟩

def Interrogate.neutral (D : Context I) (hp : ∀ i, 0<P i) :
    Interrogate δ D P (fun _ => Triple.unit) :=
  ⟨.identity hp,.identity hp,.identity hp⟩

def Interrogate.atPoint (v : Interrogate δ D P a) (w : Word δ D x) : Answer δ D a x :=
  ⟨v.lo (.refl _) w,v.hi (.refl _) w,v.mark (.refl _) w⟩

def Answer.read (h : Answer δ D a x) :
    Fast δ D (fun i => Window.result (a i) (x i)) :=
  h.lo.read.both (h.hi.read.both h.mark.read)

def Limited.atCtx (v : Limited D P a) (r : Access E D e) :
    Limited E (fun j => P (e j)) (fun j => a (e j)) := by
  obtain ⟨_,s,b⟩ := v.bounded
  exact ⟨fun _ => v.ok _,_,s.atCtx r,fun _ => b _⟩

def Limited.decode (v : Limited D P a) (t : Word δ D x)
    (u : Fast δ D (fun i => Window.result (a i) (x i))) :
    Answer δ D a x := by
  obtain ⟨B,s,b⟩ := v.bounded
  have q (i : I) := b i (x i)
  have f := t.small.sub s
  unfold Window.result at u
  exact ⟨⟨u.left,f.inside t.small q (fun i => (v.ok i).low _)⟩,
    ⟨u.right.left,f.inside t.small (fun i => Int.le_trans (q i) ((v.ok i).core.le _))
      (fun i => (v.ok i).front _)⟩,
    ⟨u.right.right,f.inside t.small (fun i => Int.le_trans (q i) ((v.ok i).above _))
      (fun i => (v.ok i).marked _)⟩⟩

theorem smallInverse {f : I → Int → Int} (p : Period δ D P)
    (c : ∀ i, Circle (P i) (f i)) (down : ∀ i z, f i z ≤ z)
    (r : ∃ B : I → Int, Short D B ∧ ∀ i z, z-B i ≤ f i z) :
    Short D (fun i => adj (P i) (f i) 0) := by
  obtain ⟨B,s,h⟩ := r
  refine (Short.int D 0).inside s
    (fun i => (adj_le (p.pos i) (c i) ..).mpr (down _ _)) ?_
  intro i
  have := h i (adj (P i) (f i) 0)
  have := adj_at (p.pos i) (c i) 0
  omega

def Limited.restore (p : Period δ D P) (u : Limited D P a) (v : Limited D P b)
    (l : ∀ i, Window.Links (P i) (a i) (b i) (d i))
    (mid : SetRead δ D (fun i => (d i).data.mid))
    (m : Fast δ D (fun i => (d i).moves (P i) (a i))) (t : Word δ D x)
    (r : Answer δ D b x) : Answer δ D a x := by
  obtain ⟨B,s,h⟩ := u.bounded
  unfold Window.moves at m
  have k := smallInverse (f:=fun i => (a i).duo.f) p (fun _ => (u.ok _).core.base)
    (fun _ => (u.ok _).low) ⟨B,s,h⟩
  have lo := sampleRead (base:=fun i => (b i).duo.f) p (fun _ => (l _).valid.1.1)
    (fun _ => (u.ok _).core.base.adjoint (p.pos _)) m.left.left k t r.lo
  have first := lo.eq (fun i => congrFun ((l i).first (p.pos i) (u.ok i)) (x i))
  have fallback : Word δ D (fun i => Duo.fallback (P i) (a i).duo (b i).duo (d i).data (x i)) :=
    ((first.lt r.lo).and (Stored.member mid (r.lo.mod p.read)).neg).word r.lo r.hi
  have j := smallInverse (f:=fun i => (a i).duo.d) p (fun _ => (u.ok _).core.high)
    (fun _ => (u.ok _).front) ⟨B,s,fun i z => Int.le_trans (h i z) ((u.ok i).core.le _)⟩
  have hi := sampleRead (base:=fun i => Duo.fallback (P i) (a i).duo (b i).duo (d i).data)
    p (fun _ => (l _).valid.1.all) (fun _ => (u.ok _).core.high.adjoint (p.pos _))
    m.right.left.left j t fallback
  have w := smallInverse (f:=fun i => (a i).mark) p (fun _ => (u.ok _).residual)
    (fun _ => (u.ok _).marked) ⟨B,s,fun i z => Int.le_trans (h i z) ((u.ok i).above _)⟩
  have mark := sampleRead (base:=fun i => (b i).mark) p (fun _ => (l _).valid.2)
    (fun _ => (u.ok _).residual.adjoint (p.pos _)) m.right.right.left w t r.mark
  exact ⟨first,hi.eq (fun i => congrFun ((l i).high (p.pos i) (u.ok i) (v.ok i)) _),
    mark.eq (fun i => congrFun ((l i).mark (p.pos i) (u.ok i)) _)⟩

end Two.Machine
