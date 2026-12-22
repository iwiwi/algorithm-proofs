module
public import Reach.ForkLayout

@[expose] public section

/-! All the predicates used to encode constraints have sparse intersection covers. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}

def holdIndex : Covers holds :=
  (cover_le (a:=start) (b:=stamp) (fun q => q.second.second.first)
    (fun q => q.second.first)).both
    ((cover_le (a:=stamp) (b:=stop) (fun q => q.second.first)
      (fun q => q.second.second.second)).flip.both
      (cover_lt (a:=ht) (b:=gate) (fun q => q.second.second) (fun q => q.second.first)).flip)

theorem holds_ix : Indexable holds :=
  ⟨holdIndex⟩

def rivalIndex : Covers rival :=
  (cover_eq (a:=fun a : Span => gate a.1) (b:=fun b : Span => gate b.1)
    (fun q => q.first.second.first) (fun q => q.first.second.first)).both
    (cover_ne (a:=fun a : Span => name a.1) (b:=fun b : Span => name b.1)
      (fun q => q.first.first) (fun q => q.first.first))

theorem rival_ix : Indexable rival :=
  ⟨rivalIndex⟩

def activeIndex : Covers (fun a : Row => holds a.1.1) :=
  holdIndex.pull (l:=fun a : Row => a.1.1) (r:=id) (fun q => q.first.first) (fun q => q)

theorem active_ix : Indexable (fun a : Row => holds a.1.1) :=
  ⟨activeIndex⟩

def forceIndex : Covers force :=
  activeIndex.both (cover_lt (a:=fun a : Row => a.2) (b:=ht)
    (fun q => q.second) (fun q => q.second.second))

theorem force_ix : Indexable force :=
  ⟨forceIndex⟩

def tieIndex : Covers tie :=
  activeIndex.both ((cover_eq (a:=ht) (b:=fun a : Row => lo a.1)
    (fun q => q.second.second) (fun q => q.first.second.first)).flip.both
    (cover_le (a:=ht) (b:=fun a : Row => a.2)
      (fun q => q.second.second) (fun q => q.second)).flip)

theorem tie_ix : Indexable tie :=
  ⟨tieIndex⟩

def conflictIndex : Covers conflict := by
  have low := cover_lt (a:=fun a : Row => lo a.1) (b:=fun b : Row => hi b.1)
    (fun q => q.first.second.first) (fun q => q.first.second.second.first)
  exact (rivalIndex.pull (l:=fun a : Row => a.1) (r:=fun b : Row => b.1)
    (fun q => q.first) (fun q => q.first)).both (low.both low.flip)

theorem conflict_ix : Indexable conflict :=
  ⟨conflictIndex⟩

noncomputable section

def bottom (L : List Leaf) (a : Arm) := Range.select holdIndex false ht L a
def peak (L : List Leaf) (a : Arm) := Range.select holdIndex true ht L a

def span (L : List Leaf) (a : Arm) : Span :=
  (a,ht ((bottom L a).getD (0,0,gate a)),
    ht ((peak L a).getD (0,0,0)),ident ((peak L a).getD (0,0,0)))

def other (T : List Span) (u : Span) := Range.select rivalIndex false lo T u

def decorate (T : List Span) (u : Span) : Row :=
  (u, lo ((other T u).getD (u.1,gate u.1,0,0)))

def rows (R : List Arm) (L : List Leaf) : List Row :=
  let T := R.map (span L)
  T.map (decorate T)

end

end Reach.LR
