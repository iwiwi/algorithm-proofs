module
public import Reach.RepairCount

@[expose] public section

/-! Cached subtrees have unique vertex sets in any disjoint vertex
hierarchy. A local edit is detected from just one node and its children. -/
namespace Reach.Tape
open Flux
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat} {l k : Layout}

def Archive.bank {R : Panel p d r L} (h : Archive M B W R) : Cache :=
  match h with
  | .leaf .. => fun l z => l = h.layout ∧ z = h.records
  | .fork _ _ child => fun l z =>
      (l = h.layout ∧ z = h.records) ∨ ∃ i, bank (child i) l z

theorem Archive.backup (h : Archive M B W R) : Backup p d r L M B W h.bank := by
  induction h with
  | @leaf R t n eq tiny =>
    intro l z m
    rw [bank] at m
    exact ⟨_,.leaf t n eq tiny,m.1.symm,m.2.symm⟩
  | @fork R C t u child ih =>
    intro l z m
    rw [bank] at m
    rcases m with ⟨rfl,rfl⟩|⟨i,v⟩
    · exact ⟨_,.fork t u child,rfl,rfl⟩
    exact ih i _ _ v

theorem Archive.saved (h : Archive M B W R) : cached h.bank h.layout := by
  refine ⟨h.records,?_⟩
  cases h
  · exact ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

theorem Archive.in_branch {t : Table M B W R} {u : Union R C}
    {child : ∀ i, Archive M B W (C i)} :
    cached (Archive.fork t u child).bank l ↔
    l = (Archive.fork t u child).layout ∨ ∃ i, cached (child i).bank l := by
  constructor
  · rintro ⟨z,m⟩
    exact m.imp And.left (fun ⟨i,k⟩ => ⟨i,z,k⟩)
  · rintro (rfl|⟨i,z,m⟩)
    · exact Archive.saved _
    · exact ⟨z,.inr ⟨i,m⟩⟩

theorem Archive.covered (h : Archive M B W R) (m : cached h.bank l) :
    ∀ x, l.area x = true → R.openSet x := by
  induction h with
  | leaf =>
    obtain ⟨_,m⟩ := m
    rw [bank] at m
    rw [m.1,layout_area]
    exact fun _ t => t
  | fork _ u _ ih =>
    rcases in_branch.mp m with eq|⟨i,v⟩
    · rw [eq,layout_area]; exact fun _ t => t
    · exact fun x t => (u.all x).mpr ⟨i,ih i v x t⟩

theorem Archive.nonzero (h : Archive M B W R) (m : cached h.bank l) :
    ∃ x, l.area x = true := by
  obtain ⟨z,k⟩ := m
  obtain ⟨Q,t,rfl,_⟩ := h.backup _ _ k
  rw [t.layout_area]
  exact Q.page.region.inhabit

theorem Union.proper (u : Union R C) {i : Bool} (h : Archive M B W (C i))
    (m : cached h.bank l) : R.area ≠ l.area := by
  intro eq
  obtain ⟨x,t⟩ := (C (!i)).page.region.inhabit
  have a : R.area x = true := (u.all x).mpr ⟨!i,t⟩
  rw [eq] at a
  have e := u.disjoint _ _ _ t (h.covered m x a)
  cases i <;> contradiction

structure Consistent (bank : Cache) : Prop where
  single : ∀ l k, cached bank l → cached bank k → l.area = k.area → l = k
  children : ∀ a f, cached bank (.fork a f) → ∀ i, cached bank (f i)

theorem Archive.consistent (h : Archive M B W R) : Consistent h.bank := by
  induction h with
  | leaf =>
    constructor
    · rintro l k ⟨_,m⟩ ⟨_,n⟩ _
      rw [bank] at m n
      exact m.1.trans n.1.symm
    · rintro a f ⟨_,m⟩
      rw [bank,layout] at m
      exact nomatch m.1
  | @fork R C t u child ih =>
    constructor
    · intro l k m n eq
      rcases in_branch.mp m with rfl|⟨i,v⟩ <;> rcases in_branch.mp n with rfl|⟨j,w⟩
      · rfl
      · rw [layout_area] at eq
        exact (u.proper _ w eq).elim
      · rw [layout_area] at eq
        exact (u.proper _ v eq.symm).elim
      · obtain ⟨x,m⟩ := (child i).nonzero v
        have a := (child i).covered v _ m
        rw [eq] at m
        obtain rfl := u.disjoint i j x a ((child j).covered w _ m)
        exact (ih i).single _ _ v w eq
    · intro a f hit i
      rcases in_branch.mp hit with eq|⟨j,m⟩
      · rw [layout] at eq
        obtain ⟨rfl,rfl⟩ := Layout.fork.inj eq
        exact in_branch.mpr (.inr ⟨i,(child i).saved⟩)
      · exact in_branch.mpr (.inr ⟨j,(ih j).children a f m i⟩)

end Reach.Tape
