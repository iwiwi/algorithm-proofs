module
public import Reach.HubStored

@[expose] public section

/-! A reusable two-sided test for interval membership and its complement, including empty intervals. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

open Word

def lower (r : Publish.Range) := (r.getD (0,0)).1
def upper (r : Publish.Range) := (r.getD (0,0)).2

theorem fast_lower : Fast lower := by intro I Γ x q; exact (q.getD (pair0 _)).first
theorem fast_upper : Fast upper := by intro I Γ x q; exact (q.getD (pair0 _)).second

theorem contains_eq (r : Publish.Range) (i : Nat) :
    Publish.contains r i = true ↔ r.isSome = true ∧ lower r ≤ i ∧ i ≤ upper r := by
  cases r <;> simp [lower,upper,Publish.contains]

def containsCover (b : Bool) :
    Covers (fun r : Publish.Range => fun i => Publish.contains r i = b) := by
  have idn : Fast (fun i : Nat => i) := fun q => q
  cases b
  · have a := cover_true (Y:=Nat) (f:=fun r : Publish.Range => !r.isSome) (fun q => q.isSome.neg)
    have l := cover_lt (a:=fun i : Nat => i) (b:=lower) @idn fast_lower
    have u := cover_lt (a:=upper) (b:=fun i : Nat => i) fast_upper @idn
    apply (a.either (l.flip.either u)).iff
    intro r i
    rw [←Bool.not_eq_true,contains_eq]
    simp only [Bool.not_eq_true']
    cases r.isSome <;> simp <;> omega
  have a := cover_true (Y:=Nat) (f:=fun r : Publish.Range => r.isSome) (fun q => q.isSome)
  have l := cover_le (a:=lower) (b:=fun i : Nat => i) fast_lower @idn
  have u := cover_le (a:=fun i : Nat => i) (b:=upper) @idn fast_upper
  exact (a.both (l.both u.flip)).iff (fun r i => (contains_eq r i).symm)

theorem index_contains (b : Bool) :
    Indexable (fun r : Publish.Range => fun i => Publish.contains r i = b) :=
  ⟨containsCover b⟩

abbrev RowKey := Nat × Nat × Publish.Range
abbrev IndexKey := Nat × Nat × Nat

def matched (r : RowKey) (t : IndexKey) :=
  r.2.1 = t.2.1 ∧ Publish.contains r.2.2 t.2.2 = true

def test : Covers matched := by
  have first := cover_eq (a:=fun r : RowKey => r.2.1) (b:=fun t : IndexKey => t.2.1)
    (fun q => q.second.first) (fun q => q.second.first)
  have second := (containsCover true).pull (l:=fun r : RowKey => r.2.2)
    (r:=fun t : IndexKey => t.2.2) (fun q => q.second.second) (fun q => q.second.second)
  exact first.both second

theorem matched_test : Indexable matched :=
  ⟨test⟩


def ranges (L : List RowKey) (R : List IndexKey) :=
  Hub.block test Prod.fst Prod.fst L R

theorem ranges_ok (L R) : Hub.link (ranges L R) x y ↔
    ∃ i t j, (x,i,t) ∈ L ∧ (y,i,j) ∈ R ∧ Publish.contains t j = true := by
  rw [ranges,Hub.link_block]
  constructor
  · rintro ⟨⟨x,i,t⟩,m,⟨y,g,j⟩,p,h,k,e,u⟩
    dsimp at h k e u
    subst_vars
    exact ⟨_,_,_,m,p,u⟩
  rintro ⟨_,_,_,m,p,u⟩
  exact ⟨_,m,_,p,rfl,rfl,rfl,u⟩

end Reach.Sweeps
