module

public import Diameter.Learn

@[expose] public section

/-!
# Why only a prefix length is needed in addition to the profile

With equal distance vectors up to translation, two local histories
of the same length have settled the same terminals. A terminal seen
in just the first history must precede any seen in just the second
one, and conversely. The fixed order at ties rules this out.
-/

namespace Diameter.Search.Memo

open Bid

def firstPrice (xs : List Bid) := (xs.getLast?.getD default).cost

def relative (xs : List Bid) := xs.map (shift (-firstPrice xs))

variable {xs ys : List Bid} {x : Bid} {v n : Nat} {d f : Nat → Int}
  {b : Block} {t : Int}

@[simp] theorem first_single (x : Bid) : firstPrice [x] = x.cost := rfl

theorem first_keep (xs : List Bid) (x : Bid) (ne : xs ≠ []) :
    firstPrice (x::xs) = firstPrice xs := by
  cases xs with
  | nil => contradiction
  | cons _ _ => rfl

theorem restore (xs : List Bid) : (relative xs).map (shift (firstPrice xs)) = xs := by
  rw [relative,List.map_map]
  have e (y : Bid) : (shift (firstPrice xs) ∘ shift (-firstPrice xs)) y = y := by
    cases y
    simp [shift]; omega
  simp [funext e]

theorem translated (xs : List Bid) (c : Int) : relative (xs.map (shift c)) = relative xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have e : firstPrice ((x::xs).map (shift c)) = c + firstPrice (x::xs) := by
      rw [firstPrice,List.getLast?_map,List.getLast?_cons,firstPrice,List.getLast?_cons]
      rfl
    unfold relative
    rw [e,List.map_map]
    apply List.map_congr_left
    intro y _
    cases y
    simp only [Function.comp_apply,shift,Bid.mk.injEq,and_true]
    omega

theorem dst_relative (xs : List Bid) : (relative xs).map Bid.dst = xs.map Bid.dst := by
  rw [relative,List.map_map]
  rfl

theorem in_restrict :
    v ∈ (restrict b xs).map Bid.dst ↔ Known xs v ∧ Touch b v := by
  constructor
  · intro m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact ⟨⟨x,(inside.mp h).1,rfl⟩,(inside.mp h).2⟩
  · rintro ⟨⟨x,m,rfl⟩,h⟩
    exact List.mem_map.mpr ⟨x,inside.mpr ⟨m,h⟩,rfl⟩

def Translate (b : Block) (d f : Nat → Int) (t : Int) :=
  ∀ v, Touch b v → f v = t + d v

theorem Translate.symm (h : Translate b d f t) : Translate b f d (-t) := by
  intro v m
  have := h v m
  omega

theorem precede (a : Prefix d n xs) {u v : Nat} (seen : Known xs u)
    (le : v ≤ n) (miss : ¬ Known xs v) : priority d u ≤ priority d v := by
  obtain ⟨x,m,rfl⟩ := seen
  have same : priority d x.dst = x := by rw [priority,←(a.2.2.1 _ m).2]
  rw [same]
  exact a.2.2.2 _ m _ le miss

theorem known_le (a : Prefix d n xs) (seen : Known xs v) : v ≤ n := by
  obtain ⟨x,m,rfl⟩ := seen
  exact (a.2.2.1 x m).1

theorem terminals (a : Prefix d n xs) (c : Prefix f n ys) (h : Translate b d f t)
    (len : (restrict b xs).length = (restrict b ys).length) :
    (restrict b xs).map Bid.dst ⊆ (restrict b ys).map Bid.dst := by
  intro u m
  obtain ⟨s,k⟩ := in_restrict.mp m
  rw [in_restrict]
  refine ⟨?_,k⟩
  apply Classical.byContradiction
  intro bad
  have sub : u :: (restrict b ys).map Bid.dst ⊆ (restrict b xs).map Bid.dst := by
    apply List.cons_subset.mpr
    refine ⟨m,?_⟩
    intro v mv
    obtain ⟨sv,kv⟩ := in_restrict.mp mv
    rw [in_restrict]
    refine ⟨?_,kv⟩
    apply Classical.byContradiction
    intro no
    have p := precede a s (known_le c sv) no
    have q := precede c sv (known_le a s) bad
    have r : priority f u ≤ priority f v := by
      have eq (w) (hw : Touch b w) : priority f w = shift t (priority d w) := by
        simp [priority,shift,h _ hw]
      rw [eq u k,eq v kv]
      exact shift_le _ p
    have e := congrArg Bid.dst (Bid.antisymm r q)
    exact bad ((show u = v from e) ▸ sv)
  have nd : (u :: (restrict b ys).map Bid.dst).Nodup :=
    List.nodup_cons.mpr ⟨fun hit => bad (in_restrict.mp hit).1,restrict_unique c.1 b⟩
  have := nd.length_le_of_subset sub
  rw [List.length_cons,List.length_map,List.length_map,len] at this
  omega

theorem order (a : History d n xs) (c : History f n ys) (h : Translate b d f t)
    (len : (restrict b xs).length = (restrict b ys).length) :
    (restrict b xs).map Bid.dst = (restrict b ys).map Bid.dst := by
  have perm := (List.perm_ext_iff_of_nodup (restrict_unique a.1.1 b)
      (restrict_unique c.1.1 b)).mpr
    (fun _ => ⟨fun m => terminals a.1 c.1 h len m,
      fun m => terminals c.1 a.1 h.symm len.symm m⟩)
  apply List.Perm.eq_of_pairwise (le:=fun u v => priority f v ≤ priority f u)
    (fun _ _ _ _ l r => congrArg Bid.dst (Bid.antisymm r l)) _ _ perm
  · rw [List.pairwise_map]
    have sub : (restrict b xs).Sublist xs := List.filter_sublist
    apply (a.2.sublist sub).imp_of_mem
    intro x y mx my s
    have eq (z : Bid) (m : z ∈ restrict b xs) : priority f z.dst = shift t z := by
      simp [priority,shift,h _ (inside.mp m).2,←(a.1.2.2.1 _ (inside.mp m).1).2]
    rw [eq _ mx,eq _ my]
    exact shift_le _ s
  · rw [List.pairwise_map]
    have sub : (restrict b ys).Sublist ys := List.filter_sublist
    apply (c.2.sublist sub).imp_of_mem
    intro x y mx my s
    have eq (z : Bid) (m : z ∈ restrict b ys) : priority f z.dst = z := by
      rw [priority,←(c.1.2.2.1 _ (inside.mp m).1).2]
    rw [eq _ mx,eq _ my]
    exact s

theorem relative_same (a : History d n xs) (c : History f n ys) (h : Translate b d f t)
    (len : (restrict b xs).length = (restrict b ys).length) :
    relative (restrict b xs) = relative (restrict b ys) := by
  have r : (restrict b xs).map (shift t) = ((restrict b xs).map Bid.dst).map (priority f) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x m
    simp [priority,shift,h _ (inside.mp m).2,←(a.1.2.2.1 _ (inside.mp m).1).2]
  have s : (restrict b ys) = ((restrict b ys).map Bid.dst).map (priority f) := by
    rw [List.map_map]
    symm
    have eq : (restrict b ys).map (priority f ∘ Bid.dst) = (restrict b ys).map id := by
      apply List.map_congr_left
      intro y m
      simp [priority,←(c.1.2.2.1 _ (inside.mp m).1).2]
    simpa using eq
  rw [order a c h len,←s] at r
  rw [←r,translated]

end Diameter.Search.Memo
