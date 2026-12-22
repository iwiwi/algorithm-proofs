module
public import Reach.PlainJoin

@[expose] public section

/-! Compile the sign choice as a sparse binary predicate, including complementary tests. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

theorem plainW_ok (g : Drawn c T E) (h : Cert E (graph l) T) :
    Ordinary E T (Hub.link (plainW c l)) := by
  intro x y
  simp only [plainW,Hub.link_plus,within_link g h,between_link g h,betweenSides,on]
  cases c.side x <;> cases c.side y <;> simp

abbrev Stripe := Publish.Range × Publish.Range
def pickBit (r : Stripe) (i : Nat) := Publish.choose r.1 r.2 i

theorem touch_fast : Fast (fun r : Stripe => touches r.1 r.2) := by
  intro I Γ x q
  have a := fast_lower q.second
  exact (q.second.isSome.both (q.first.isSome.both
    (((fast_lower q.first).le a).both (a.le (fast_upper q.first))))).congr (by
      intro i; obtain ⟨r,s⟩ := x i
      cases s <;> cases r <;> simp [lower,upper,touches,Publish.contains] <;> rfl)

def stripeCover (b : Bool) : Covers (fun r i => pickBit r i = b) := by
  have y := cover_true (Y:=Nat) (f:=fun r : Stripe => touches r.1 r.2) touch_fast
  have n := cover_true (Y:=Nat) (f:=fun r : Stripe => !touches r.1 r.2)
    (fun q => (touch_fast q).neg)
  have p := (containsCover b).pull (l:=fun r : Stripe => r.2)
    (r:=fun i : Nat => i) (fun q => q.second) (fun q => q)
  have q := (containsCover (!b)).pull (l:=fun r : Stripe => r.1)
    (r:=fun i : Nat => i) (fun q => q.first) (fun q => q)
  apply ((y.both p).either (n.both q)).iff
  intro r i
  unfold pickBit Publish.choose
  cases touches r.1 r.2 <;> cases b <;> simp

theorem stripe_test (b : Bool) : Indexable (fun r i => pickBit r i = b) :=
  ⟨stripeCover b⟩

abbrev Rect := Nat × Nat × Stripe × Stripe
abbrev Pin := Nat × Nat × Bool × Nat

def accepted (b : Bool) (r : Rect) (p : Pin) :=
  r.2.1 = p.2.1 ∧
    (if p.2.2.1 then pickBit r.2.2.2 p.2.2.2 else pickBit r.2.2.1 p.2.2.2) = b

def bitIndex (b : Bool) : Covers (accepted b) := by
  have id := cover_eq (a:=fun r : Rect => r.2.1) (b:=fun p : Pin => p.2.1)
    (fun q => q.second.first) (fun q => q.second.first)
  have a := cover_true (Y:=Rect) (f:=fun p : Pin => p.2.2.1) (fun q => q.second.second.first)
  have d := cover_true (Y:=Rect) (f:=fun p : Pin => !p.2.2.1) (fun q => q.second.second.first.neg)
  have y := (stripeCover b).pull (l:=fun r : Rect => r.2.2.2)
    (r:=fun p : Pin => p.2.2.2) (fun q => q.second.second.second) (fun q => q.second.second.second)
  have n := (stripeCover b).pull (l:=fun r : Rect => r.2.2.1)
    (r:=fun p : Pin => p.2.2.2) (fun q => q.second.second.first) (fun q => q.second.second.second)
  apply (id.both ((a.flip.both y).either (d.flip.both n))).iff
  intro r p
  unfold accepted
  cases p.2.2.1 <;> simp

theorem accepted_test (b : Bool) : Indexable (accepted b) :=
  ⟨bitIndex b⟩


end Reach.Sweeps
