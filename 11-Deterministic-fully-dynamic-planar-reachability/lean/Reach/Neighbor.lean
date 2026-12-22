module
public import Reach.SlotNames

@[expose] public section

/-! Local comparison without edge names. Matching is by ordered
endpoints and the two directed flags. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

variable {v : V} {w : Y} {t : Bool} {g : Dart E → Nat} {h : Dart J → Nat}

structure Paired (p : Ends V E) (q : Ends Y J) (M : Signal (Dart E)) (N : Signal (Dart J))
    (a : V → Nat) (b : Y → Nat) (x : Dart E) (y : Dart J) : Prop where
  pair : key p a x = key q b y
  out : M x = N y
  back : M (twin x) = N (twin y)

def neighbors (s : Dart J → Dart J) (t : Bool) (y z : Dart J) :=
  if t then s z = y else s y = z

structure Compare (p : Ends V E) (q : Ends Y J) (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (a : V → Nat) (b : Y → Nat)
    (v : V) (w : Y) (t : Bool) : Prop where
  root : a v = b w
  around : ∀ x, site p x = v → ∃ y z,
    Paired p q M N a b x y ∧ key p a (r x) = key q b z ∧ neighbors s t y z
  onto : ∀ y, site q y = w → ∃ x, site p x = v ∧ key p a x = key q b y

theorem bits {u : E → J}
    (e : Paired p q M N a b x (carry u x)) (i : Bool) :
    N (u x.1,i) = M (x.1,i) := by
  rcases x with ⟨z,o⟩
  cases o <;> cases i
  · exact e.out.symm
  · exact e.back.symm
  · exact e.back.symm
  · exact e.out.symm

theorem Compare.aligned (z : Compare p q r s M N a b v w t)
    (i : Inject b) (sp : sorted p a) (sq : sorted q b)
    {u} (names : Renames p q a b u) (stable : respects p q a b g h) :
    Aligned p q r s M N (point p a g) (point q b h) u v w t := by
  have atEdge (x : Dart E) (l : site p x = v) :
      Paired p q M N a b x (carry u x) ∧ neighbors s t (carry u x) (carry u (r x)) := by
    obtain ⟨y,j,t,n,c⟩ := z.around _ l
    rw [names.lift sp sq t.pair,names.lift sp sq n]
    exact ⟨t,c⟩
  refine ⟨congrArg (4*·) z.root.symm,?_,?_,?_,?_,?_,?_⟩
  · intro x l
    have f : a (site p x) = b (site q (carry u x)) := (Prod.mk.inj (atEdge x l).1.pair).1
    rw [l,z.root] at f; exact i f.symm
  · intro x l c
    have f : pair p a x.1 = pair q b (u x.1) := same_pair sp sq (atEdge x l).1.pair
    exact same_name stable (all_keys f c)
  · exact fun x l => bits (atEdge x l).1
  · intro y l
    obtain ⟨x,m,f⟩ := z.onto _ l
    exact ⟨x,m,names.lift sp sq f⟩
  · rintro rfl x l; exact (atEdge x l).2
  · rintro rfl x l; exact (atEdge x l).2

theorem Paired.remapBoth (m : Paired p q M N a b x y) (f : Signal E) (l : Signal J) :
    Paired (rev p f) (rev q l) (flags M f) (flags N l) a b (remap f x) (remap l y) := by
  refine ⟨by rw [renumber,renumber,m.pair],?_,?_⟩
  · simp [flags,again,m.out]
  · simp [flags,flip,again,m.back]

theorem Compare.transport (e : Compare p q r s M N a b v w t) (f : Signal E) (l : Signal J) :
    Compare (rev p f) (rev q l) (reord r f) (reord s l) (flags M f) (flags N l) a b v w t := by
  refine ⟨e.root,?_,?_⟩
  · intro x m
    rw [same] at m
    obtain ⟨y,z,u,c,j⟩ := e.around _ m
    refine ⟨remap l y,remap l z,?_,?_,?_⟩
    · have q := u.remapBoth f l
      rwa [again] at q
    · change key _ a (remap f (r (remap f x))) = _
      rw [renumber,renumber,c]
    · cases t <;> simp [neighbors,reord,again] at j ⊢ <;> rw [j]
  · intro y h
    rw [same] at h
    obtain ⟨x,m,k⟩ := e.onto _ h
    refine ⟨remap f x,(retag _ _ _).trans m,?_⟩
    rw [renumber,k,← renumber q b l,again]

theorem preserves_orientation (e : respects p q a b g h) (f : Signal E) (l : Signal J) :
    respects (rev p f) (rev q l) a b (g ∘ remap f) (h ∘ remap l) := by
  intro x y m
  apply e
  rw [← renumber p a f,← renumber q b l,again,again,m]

end Reach.Naming
