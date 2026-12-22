module
public import Reach.Catalogue

@[expose] public section

/-! Count nodes that are new or have different child vertex sets.
An unchanged local node may still need recomputing if it is on an
ancestor path. This accounts for that propagation. -/
namespace Reach.Tape
open Flux
variable {bank : Cache} {l : Layout}

def children : Layout → Option (Bool → Signal Nat)
  | .leaf _ => none
  | .fork _ c => some (fun i => (c i).area)

def found (bank : Cache) (l : Layout) :=
  ∃ k, cached bank k ∧ k.area = l.area ∧ children k = children l

open Classical in
noncomputable def newNode (bank : Cache) (l : Layout) := if found bank l then 0 else 1

noncomputable def edits (bank : Cache) : Layout → Nat
  | .leaf a => newNode bank (.leaf a)
  | .fork a k => newNode bank (.fork a k) + edits bank (k false) + edits bank (k true)

theorem local_leaf {a} (h : found bank (.leaf a)) : cached bank (.leaf a) := by
  obtain ⟨k,m,r,q⟩ := h
  cases k
  · simp [Layout.area] at r; subst_vars; exact m
  · contradiction

theorem local_fork {a f} (ok : Consistent bank) (h : found bank (.fork a f))
    (sub : ∀ i, cached bank (f i)) : cached bank (.fork a f) := by
  obtain ⟨k,m,r,q⟩ := h
  cases k with
  | leaf => contradiction
  | fork b w =>
    change b = a at r
    subst b
    have e := Option.some.inj q
    have z : w = f := funext (fun i => ok.single _ _ (ok.children _ _ m i) (sub i)
      (congrFun e i))
    subst w; exact m

theorem no_edits (ok : Consistent bank) (zero : edits bank l = 0) : cached bank l := by
  classical
  induction l with
  | leaf =>
    rw [edits,newNode] at zero
    apply local_leaf; split at zero <;> first | assumption | contradiction
  | fork a f ih =>
    rw [edits,newNode] at zero
    split at zero
    · rename_i t
      exact local_fork ok t (fun i => ih i (by cases i <;> omega))
    · omega

theorem charges (ok : Consistent bank) (l : Layout) : changes bank l ≤ edits bank l := by
  classical
  have hit (k : Layout) : absent bank k ≤ edits bank k := by
    rw [absent]
    split
    · exact Nat.zero_le _
    · rename_i m
      exact Nat.pos_of_ne_zero (fun e => m (no_edits ok e))
  induction l with
  | leaf a => exact hit (.leaf a)
  | fork a f ih =>
    rw [changes]
    exact Nat.max_le.mpr ⟨hit _,by rw [edits]; have := ih false; have := ih true; omega⟩

noncomputable def mergeCount (bank : Cache) (k : Nat) (l : Layout) := (l.height+1)*(edits bank l+k)

variable {E F : Type} [DecidableEq F] [DecidableEq E] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {B W : Nat} {D : PredV Nat}

theorem Guide.edits (g : Guide B W R l) (ok : Consistent bank)
    {k : Nat} (marks : Budget D k) : Tape.fee bank D l ≤ mergeCount bank k l :=
  Nat.le_trans (g.fee _ marks) (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (charges ok l) _))

end Reach.Tape
