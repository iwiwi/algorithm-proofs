module
public import Reach.Tag

@[expose] public section

/-! Dynamic invariant on one fixed snapshot. Even after disconnection,
all dual labels, incidences and ranks refer to the original map. -/
namespace Reach.Decrement
open Flux Portal

structure State (V E : Type) where
  X : PredV E
  B : PredV E
  f : V → V
  on : PredV V
  A : Rel V
  tag : V × V → E

variable {V E : Type} {d : Ends V E} {L F : List E} {r : V}
  {level : V → Nat} {R : Nat} {e : E}
  {s u : State V E}

def chosen (s : State V E) := Tag.listed s.A s.tag
def blocked (s : State V E) := Free.unite (Free.unite s.X s.B) (chosen s)
def surviving (L : List E) (s : State V E) (e : E) := e ∈ L ∧ ¬s.X e
def tree (L : List E) (s : State V E) (e : E) := e ∈ L ∧ ¬blocked s e

structure Valid (d : Ends V E) (L F : List E) (r : V) (level : V → Nat) (R : Nat)
    (s : State V E) : Prop where
  free : Free.Good d L F s.X s.B s.f
  upper : Ready (whole d L) s.A s.on level s.f r R
  names : Tag.Valid d L s.A s.f s.tag

structure Advance (L : List E) (s u : State V E) (e : E) : Prop where
  deleted : u.X = Free.insert s.X e
  lost : ∀ a, tree L s a → ¬tree L u a → a = e
  gains : Budget (fun a => tree L u a ∧ ¬tree L s a) 1

theorem subset (L : List E) (s : State V E) (e) (m : tree L s e) : surviving L s e :=
  ⟨m.1,fun x => m.2 (.inl (.inl x))⟩

theorem from_drop (s u : State V E) (e : E)
    (del : u.X = Free.insert s.X e)
    (paid : ∀ a, u.B a → s.B a)
    (tags : ∀ a, chosen u a → chosen s a)
    (drop : Budget (fun a => (s.B a ∧ ¬u.B a) ∨ (chosen s a ∧ ¬chosen u a)) 1) :
    Advance L s u e := by
  constructor
  · exact del
  · intro a m h
    by_cases eq : a = e
    · exact eq
    apply False.elim
    apply h
    refine ⟨m.1,?_⟩
    rintro ((died|b)|t)
    · rw [del] at died
      exact m.2 (.inl (.inl (died.resolve_right eq)))
    · exact m.2 (.inl (.inr (paid _ b)))
    · exact m.2 (.inr (tags _ t))
  · apply drop.sub (Nat.le_refl _)
    rintro a ⟨m,h⟩
    have k : blocked s a := Classical.byContradiction (fun off => h ⟨m.1,off⟩)
    rcases k with (x|b)|t
    · have d : u.X a := by rw [del]; exact .inl x
      exact False.elim (m.2 (.inl (.inl d)))
    · exact .inl ⟨b,fun v => m.2 (.inl (.inr v))⟩
    · exact .inr ⟨t,fun v => m.2 (.inr v)⟩

variable [DecidableEq V]

theorem external (h : Valid d L F r level R s) {x y : V}
    (m : e ∈ L) (j : joins d e x y) (ne : s.f x ≠ s.f y)
    (low : level (s.f x) ≤ level (s.f y)) :
    ∃ u, Valid d L F r level R u ∧ Advance L s u e := by
  have q := h.upper.tree
  obtain ⟨g,newTags,keep,one⟩ := Tag.contraction q.arbo h.names (q.active x) (q.active y) ne low
  let next : State V E :=
    ⟨Free.insert s.X e,s.B,newRep s.f x y,Arbo.smaller s.on (s.f y),
     Arbo.contract s.A (s.f x) (s.f y),g⟩
  have forward : whole d L x y := ⟨e,m,j⟩
  have backward : whole d L y x := ⟨e,m,j.symm⟩
  refine ⟨next,⟨Free.joined h.free m j ne,h.upper.update forward backward ne low,newTags⟩,
    from_drop s next e rfl (fun _ b => b) keep (one.sub (Nat.le_refl _) ?_)⟩
  rintro a (⟨b,k⟩|z)
  · exact False.elim (k b)
  · exact z

theorem update (h : Valid d L F r level R s) (m : e ∈ L) :
    ∃ u, Valid d L F r level R u ∧ Advance L s u e := by
  by_cases eq : s.f (d e).1 = s.f (d e).2
  · obtain ⟨B,v,keep,one⟩ := Free.internal h.free m eq
    let next := {s with X := Free.insert s.X e, B := B}
    refine ⟨next,⟨v,h.upper,h.names⟩,from_drop s next e rfl keep
       (fun _ k => k) (one.sub (Nat.le_refl _) ?_)⟩
    rintro a (k|⟨z,l⟩)
    · exact k
    · exact False.elim (l z)
  rcases Nat.le_total (level (s.f (d e).1)) (level (s.f (d e).2)) with a|b
  · exact external h m (.inl rfl) eq a
  · exact external h m (.inr rfl) (Ne.symm eq) b

inductive Trace (d : Ends V E) (L F : List E) (r : V) (level : V → Nat) (R : Nat) :
    State V E → List E → State V E → Prop where
  | nil (s : State V E) : Trace d L F r level R s [] s
  | step {s u z : State V E} {a : E} {l : List E} : Valid d L F r level R u → Advance L s u a →
      Trace d L F r level R u l z → Trace d L F r level R s (a::l) z

theorem run (h : Valid d L F r level R s) (D : List E) (sub : D ⊆ L) :
    ∃ u, Trace d L F r level R s D u ∧ Valid d L F r level R u ∧
      ∀ a, u.X a ↔ s.X a ∨ a ∈ D := by
  induction D generalizing s with
  | nil => exact ⟨s,.nil _,h,by simp⟩
  | cons e t ih =>
    obtain ⟨u,v,k⟩ := update (e := e) h (sub (.head _))
    obtain ⟨z,path,ok,endX⟩ := ih v (fun _ x => sub (.tail _ x))
    refine ⟨z,.step v k path,ok,?_⟩
    intro a
    rw [endX,k.deleted,List.mem_cons]
    exact or_assoc

variable {P : Type} [DecidableEq P] [DecidableEq E] [Inhabited E]
  {p : Ends P E} {U : List P} {W : List V}

theorem start (map : Sphere p d L U W) (sub : Cubic p L) (positive : 0 < R) (r : V) :
    ∃ (level : V → Nat) (F : List E) (s : State V E), R*F.length ≤ W.length ∧ Valid d L F r level R s ∧ ∀ e, ¬s.X e := by
  obtain ⟨level,i,f,A,C,_,_,order,inclusion,small,reach,inside,q⟩ :=
    map.initialize sub positive r
  obtain ⟨tag,read⟩ := Tag.labels q.tree
  have kept : names C ⊆ L := fun _ m => (List.mem_filter.mp (inclusion m)).1
  let s : State V E := ⟨fun _ => False,fun e => e ∈ names C,f,fun x => f x = x,A,tag⟩
  exact ⟨level,names C,s,small,⟨Free.init order kept reach inside,q,read⟩,fun _ h => h⟩

end Reach.Decrement
