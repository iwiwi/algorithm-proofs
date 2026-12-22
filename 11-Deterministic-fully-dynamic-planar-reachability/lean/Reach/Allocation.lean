module
public import Reach.Seating

@[expose] public section

/-! A list of at most two occupied faces. Two names are supplied in
all cases by repeating the only name or using a free default. -/
namespace Reach.Tape
open Flux
variable {J X : Type} {w : List J} {tag : X → J} {f : Bool → J}

structure Names (tag : X → J) (f : Bool → J) (two : Bool) (extra : List J) : Prop where
  cover : ∀ x, tag x = f false ∨ tag x = f true
  one : two = false → f true = f false
  pair : two = true → ∀ j, ∃ x, tag x = f j
  distinct : two = true → f false ≠ f true
  all : two = true → ∀ j, Universe (f (!j)::f j::extra)
  single : two = false → Universe extra

theorem three {a b c : J} (h : w.length ≤ 2)
    (l : a ∈ w) (m : b ∈ w) (n : c ∈ w) (ne : a ≠ b) : c = a ∨ c = b := by
  cases w with
  | nil => contradiction
  | cons x t =>
    cases t with
    | nil => simp_all
    | cons y u =>
      have e : u = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
      subst u
      simp at l m n
      grind

theorem take_two [DecidableEq J] {a b : J} (h : Universe w) (ne : a ≠ b) :
    ∃ t, Universe (a::b::t) ∧ Universe (b::a::t) := by
  have sub : [a,b] ⊆ w := fun x _ => h.all x
  obtain ⟨t,k⟩ := take_labels (by simp [ne]) sub
  have g : w.Perm (b::a::t) := k.trans (List.Perm.swap _ _ _)
  exact ⟨t,⟨k.nodup_iff.mp h.unique,fun x => k.subset (h.all x),a,.head _⟩,
    ⟨g.nodup_iff.mp h.unique,fun x => g.subset (h.all x),b,.head _⟩⟩

theorem names (h : Universe w) (q : Budget (imageOf tag) 2) :
    ∃ f two extra, Names tag f two extra := by
  classical
  obtain ⟨d,_⟩ := h.root
  by_cases many : ∃ x y, tag x ≠ tag y
  · obtain ⟨x,y,n⟩ := many
    obtain ⟨w,len,all⟩ := q
    obtain ⟨t,g,b⟩ := take_two h n
    let f : Bool → J := fun v => if v then tag y else tag x
    refine ⟨f,true,t,?_,by simp,?_,fun _ => n,?_,by simp⟩
    · intro z
      exact three len (all _ ⟨x,rfl⟩) (all _ ⟨y,rfl⟩) (all _ ⟨z,rfl⟩) n
    · intro _ j
      cases j
      · exact ⟨x,rfl⟩
      · exact ⟨y,rfl⟩
    · intro _ j
      cases j
      · exact b
      · exact g
  have value : ∃ a, ∀ x, tag x = a := by
    by_cases hit : ∃ x : X, True
    · obtain ⟨x,_⟩ := hit
      exact ⟨tag x,fun y => Classical.byContradiction (fun n => many ⟨y,x,n⟩)⟩
    exact ⟨d,fun y => False.elim (hit ⟨y,trivial⟩)⟩
  obtain ⟨a,e⟩ := value
  exact ⟨fun _ => a,false,w,fun x => .inl (e x),fun _ => rfl,
    by simp,by simp,by simp,fun _ => h⟩

variable {two : Bool} {extra : List J} {g : X → X} {seq : J → List X}
def rows (f : Bool → J) (two : Bool) (seq : J → List X) (b : Bool) :=
  if b && !two then [] else seq (f b)

theorem assigned (n : Names tag f two extra) (v : ∀ j, Loop g tag j (seq j))
    {u : X → Nat} (h : Inject u) : Seating u (rows f two seq) := by
  refine ⟨h,?_,?_,?_⟩
  · intro x
    rcases n.cover x with l|r
    · exact ⟨false,((v _).full x).mpr l⟩
    cases op : two
    · exact ⟨false,((v _).full x).mpr (r.trans (n.one op))⟩
    · exact ⟨true,((v _).full x).mpr r⟩
  · intro j
    unfold rows; split
    · exact .nil
    · exact (v _).once
  · intro x l r
    cases op : two
    · simp [rows,op] at r
    · simp only [rows,op,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at l r
      exact n.distinct op (((v _).full x).mp l |>.symm.trans (((v _).full x).mp r))

theorem assigned_both (n : Names tag f two extra) (v : ∀ j, Loop g tag j (seq j))
    (on : two = true) (j : Bool) : rows f two seq j ≠ [] := by
  obtain ⟨x,m⟩ := n.pair on j
  have t := ((v (f j)).full x).mpr m
  simp [rows,on]
  exact fun e => by simp [e] at t

theorem Names.hidden (n : Names tag f two extra) (j : J)
    (miss : ¬imageOf tag j) : j ∈ extra := by
  cases e : two
  · exact (n.single e).all _
  obtain ⟨x,a⟩ := n.pair e false
  obtain ⟨y,b⟩ := n.pair e true
  rcases List.mem_cons.mp ((n.all e true).all j) with eq|l
  · exact False.elim (miss ⟨x,a.trans eq.symm⟩)
  rcases List.mem_cons.mp l with eq|l
  · exact False.elim (miss ⟨y,b.trans eq.symm⟩)
  exact l

end Reach.Tape
