module
public import Reach.RankBucket

@[expose] public section

/-! The directory stores a least pair per bucket. Even an unsuccessful lookup selects a single valid bucket. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

variable {e f : Key n} {i j : Nat}

def lowerKey (L : List (Key n)) (i : Nat) (e : Key n) :=
  stored L i e ∧ ∀ f, stored L i f → value e ≤ value f

theorem least_stored (m : stored L i e) : ∃ f, lowerKey L i f := by
  obtain ⟨_,⟨f,k,rfl⟩,q⟩ := least_hit (P:=fun j => ∃ f, stored L i f ∧ value f=j) ⟨_,_,m,rfl⟩
  exact ⟨_,k,fun g t => q _ ⟨_,t,rfl⟩⟩

noncomputable def fence (L : List (Key n)) (i : Nat) : Option (Key n) :=
  open Classical in if h : ∃ f, lowerKey L i f then some (Classical.choose h) else none

theorem fence_lower (h : fence L i = some e) : lowerKey L i e := by
  unfold fence at h
  split at h
  · rename_i t
    exact Option.some.inj h ▸ Classical.choose_spec t
  contradiction

theorem fence_present (m : stored L i e) : ∃ f, fence L i = some f ∧ value f ≤ value e := by
  have h := least_stored m
  exact ⟨_,dite_eq_left h,(Classical.choose_spec h).2 _ m⟩

abbrev Index (n : Nat) := List (Option (Key n))

noncomputable def index (L : List (Key n)) : Index n :=
  (List.range (bins n)).map (fence L)

theorem index_read (L : List (Key n)) (h : i < bins n) :
    (index L)[i]? = some (fence L i) := by
  simp only [index,List.getElem?_map,List.getElem?_range h,Option.map_some]

def priorKey (I : Index n) (e : Key n) (i : Nat) :=
  i < bins n ∧ ∃ f, I[i]? = some (some f) ∧ value f ≤ value e

def chosenBin (I : Index n) (e : Key n) (i : Nat) :=
  priorKey I e i ∧ ∀ j, priorKey I e j → j ≤ i

noncomputable def seek (I : Index n) (e : Key n) :=
  open Classical in if h : ∃ i, chosenBin I e i then Classical.choose h else 0

theorem seek_bound (I : Index n) (e : Key n) : seek I e < bins n := by
  unfold seek
  split
  · rename_i h; exact (Classical.choose_spec h).1.1
  have := radius_pos n; unfold bins; omega

theorem seek_present (s : L.Nodup) (q : L.length ≤ 7*n) (h : e ∈ L) :
    seek (index L) e = bin L e := by
  have b := bin_bound s q h
  obtain ⟨f,k,a⟩ := fence_present (i:=bin L e) ⟨h,rfl⟩
  have w : chosenBin (index L) e (bin L e) := by
    refine ⟨⟨b,f,by rw [index_read _ b,k],a⟩,?_⟩
    rintro j ⟨v,g,t,l⟩
    rw [index_read _ v] at t
    exact stored_order (fence_lower (Option.some.inj t)).1 l
  have z : ∃ i, chosenBin (index L) e i := ⟨_,w⟩
  rw [seek,dite_eq_left z]
  have t := Classical.choose_spec z
  exact Nat.le_antisymm (w.2 _ t.1) (t.2 _ w.1)

theorem index_words {b : Nat} (h : n+3 ≤ b) :
    Fits b (bins n * 4) (fun I : Index n => I.length ≤ bins n) := by
  apply (((key_words (n:=n) (b:=b) (by omega)).option (by omega)).list (by omega) (bins n)).sub
  intro I t
  exact ⟨t,fun x _ => by cases x <;> exact trivial⟩

end Reach.Snapshot
