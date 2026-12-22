module
public import Reach.TreeEdits

@[expose] public section

/-! A certified step of archive repair. The old root need not
coincide with the new root. Input complexity parameters are the
number of local topology edits and marked vertices. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

variable [DecidableEq E] [DecidableEq J] {M : E → Rel Nat} {N : J → Rel Nat} {B W : Nat}
    {turn : Signal Nat} {D : PredV Nat} {l : Layout} {bank : Cache}

def Updates (q : Ends Nat J) (c : Ends K J) (s : Dart J → Dart J) (A : List J)
    (N : J → Rel Nat) (B W : Nat) (bank : Cache) (k : Nat) (l : Layout) :=
  ∃ (P : Panel q c s A) (h : Archive N B W P) (f visits cost : Nat),
    h.layout = l ∧ Repair bank h f visits cost ∧ f ≤ mergeCount bank k l ∧
    visits ≤ 2*f+1 ∧ cost ≤ f*(3*itemMax W+3) ∧ h.height = l.height ∧
    h.nodes+1 = 2*l.leaves ∧ h.payload ≤ (l.height+1)*((rate W+1)*(2*A.length)) ∧
    ∀ (a : Sources q N) x y, l.area x = true → l.area y = true →
      h.service a x y ≤ Archive.serviceMax l.height W ∧
      (h.evaluate a x y = true ↔ Path (P.relation N) x y)

omit [DecidableEq E] in
theorem repair_certified (access : Accessible q c s A N B W bank D l.area)
    (all : Consistent bank)
    (g : Guide B W S l) (dir : Oriented q N) (full : Full c A)
    {k : Nat} (count : Budget D k) :
    Updates q c s A N B W bank k l := by
  obtain ⟨P,h,f,v,rfl,job⟩ := repair_with access g (fun _ x => x) dir full
  obtain ⟨time,read⟩ := job.charges
  obtain ⟨height,size⟩ := h.layout_size
  refine ⟨P,h,_,f,v,rfl,job,g.edits all count,time,read,height.symm,
    by rw [h.nodes_le,size],by rw [height]; exact h.space,?_⟩
  intro a x y ux vy
  rw [Archive.layout_area] at ux vy
  rw [height]
  exact ⟨h.cost_all a x y,h.solve a x y ux vy⟩

theorem patch_results (change : LocalPatch p q r s M N u D turn)
    (inv : Backup p d r L M B W bank) (all : Consistent bank)
    (whole : ∃ t : List K, Universe t)
    (g : Guide B W S l) (dir : Oriented q N) (full : Full c A)
    {k : Nat} (count : Budget D k) :
    Updates q c s A N B W bank k l :=
  repair_certified (accessible change inv whole) all g dir full count

theorem archive_patch (change : LocalPatch p q r s M N u D turn)
    (old : Archive M B W R) (whole : ∃ t : List K, Universe t)
    (g : Guide B W S l) (dir : Oriented q N) (full : Full c A)
    {k : Nat} (count : Budget D k) :
    Updates q c s A N B W old.bank k l :=
  patch_results change old.backup old.consistent whole g dir full count

end Reach.Tape
