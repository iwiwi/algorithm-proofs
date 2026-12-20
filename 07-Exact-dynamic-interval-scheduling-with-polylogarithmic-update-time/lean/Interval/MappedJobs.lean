module

public import Interval.RunFees

@[expose] public section

/-! An order embedding for the analysis only. The machine does not
compute any of these ranks or carry the list X. -/
namespace Interval.Direct
open OrderedKeys (Token Tree finish)

variable {τ : Domain}

def Known (X : Times τ) (i : Job τ.T) : Prop := i.l ∈ X ∧ i.r ∈ X

def Seen (X : Times τ) (p : Pool τ.T) : Prop := ∀ i ∈ p, Known X i

def coord (X : Times τ) (t : τ.T) := (Point.center t).val X

def num (X : Times τ) (i : Job τ.T) : Job :=
  if h : coord X i.l < coord X i.r then ⟨i.key, coord X i.l, coord X i.r, h⟩
  else ⟨i.key,0,1,by decide⟩

def image (X : Times τ) (p : Pool τ.T) := p.map (num X)

def localJobs (X : Times τ) (f : Fresh) (p : Pool τ.T) :=
  p.filter fun i => f (num X i)

def older (X : Times τ) (f : Fresh) (p : Pool τ.T) :=
  p.filter fun i => !f (num X i)

variable {X : Times τ} {p q : Pool τ.T} {i j : Job τ.T}
  {a b : τ.T} {f : Fresh}

theorem coord_lt (ha : a ∈ X) (lt : a < b) : coord X a < coord X b := by
  have := rank_lt ha lt
  simp only [coord, Point.center, Point.val]
  omega

theorem coord_le (ha : a ∈ X) (le : a ≤ b) : coord X a ≤ coord X b := by
  rcases Domain.le_cases le with lt | rfl
  · exact Nat.le_of_lt (coord_lt ha lt)
  · exact Nat.le_refl _

theorem coord_iff (ha : a ∈ X) (hb : b ∈ X) : coord X a ≤ coord X b ↔ a ≤ b :=
  ⟨fun h bad => Nat.not_lt_of_ge h (coord_lt hb bad), coord_le ha⟩

theorem Known.coords (h : Known X i) :
    (num X i).l = coord X i.l ∧ (num X i).r = coord X i.r := by
  simp [num, coord_lt h.1 i.pos]

theorem Known.real (h : Known X i) : (Point.center i.r).Real X := ⟨h.2,rfl⟩

@[simp] theorem num_key (X : Times τ) (i : Job τ.T) : (num X i).key = i.key := by
  unfold num; split <;> rfl

@[simp] theorem image_keys (X : Times τ) (p : Pool τ.T) :
    (image X p).map Job.key = p.map Job.key := by simp [image, Function.comp_def]

@[simp] theorem image_length (X : Times τ) (p : Pool τ.T) :
    (image X p).length = p.length := List.length_map _

@[simp] theorem image_append (X : Times τ) (p q : Pool τ.T) :
    image X (p++q) = image X p ++ image X q := List.map_append

theorem image_batch (X : Times τ) (p : Pool τ.T) (f : Fresh) :
    image X (localJobs X f p) = batchOf f (image X p) := by
  simp [image, localJobs, batchOf, List.filter_map, Function.comp_def]

theorem image_base (X : Times τ) (p : Pool τ.T) (f : Fresh) :
    image X (older X f p) = baseOf f (image X p) := by
  simp [image, older, baseOf, List.filter_map, Function.comp_def]

theorem Known.compatible (hi : Known X i) (hj : Known X j) :
    Compatible (num X i) (num X j) ↔ Compatible i j := by
  simp only [Compatible, hi.coords.2, hj.coords.1, hj.coords.2, hi.coords.1,
    coord_iff hi.2 hj.1, coord_iff hj.2 hi.1]

theorem Seen.independent (e : Seen X p) (sub : q ⊆ p) :
    Independent (image X p) (image X q) ↔ Independent p q := by
  constructor
  · intro h
    refine ⟨sub, ?_⟩
    have pw := List.pairwise_map.mp h.2
    exact pw.imp_of_mem (fun mi mj rel => ((e _ (sub mi)).compatible (e _ (sub mj))).mp rel)
  · intro h
    refine ⟨List.map_subset _ sub, List.pairwise_map.mpr ?_⟩
    exact h.2.imp_of_mem (fun mi mj rel => ((e _ (sub mi)).compatible (e _ (sub mj))).mpr rel)

theorem Seen.optimal {k : Nat} (e : Seen X p) (opt : Optimal (image X p) 0 k) :
    MaximumPacking p k := by
  rw [packing_iff] at opt
  obtain ⟨⟨v, h, eq⟩, upper⟩ := opt
  obtain ⟨z, sub, hz⟩ := OrderedKeys.lift_list h.1
  subst v
  refine ⟨⟨z, (e.independent sub).mp h, by simpa using eq⟩, ?_⟩
  intro y hy
  simpa using upper _ ((e.independent hy.1).mpr hy)

theorem mapped_removal (e : Excise p i q) : Excise (image X p) (num X i) (image X q) := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  exact ⟨image X u, image X v, by rw [image_append]; rfl, image_append ..⟩

theorem mapped_change (e : Excise p i q) {B : Nat} {G A : List Nat}
    (sorted : Sorted (image X p)) (starts : Starts B (image X p))
    (keep : G ⊆ A) (add : (num X i).r ∈ A) (room : A.length ≤ G.length + 1) :
    Change B (image X p) (image X q) (imageOf (image X p) G)
      (imageOf (image X q) A) (scan (image X q) (num X i).r).last := by
  obtain ⟨l,r,hp,hq⟩ := mapped_removal (X := X) e
  rw [hp] at sorted starts ⊢
  rw [hq]
  have b : Ends (num X i).r l := fun j hj =>
    (List.pairwise_append.mp sorted).2.2 j hj _ (by simp)
  rw [scan_ghost r b]
  exact change_of_delete sorted starts keep add room

end Interval.Direct
