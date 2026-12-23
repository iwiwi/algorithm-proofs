module

public import Fast.Program

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Permutation of the first n indices, with no condition outside that interval. -/
structure Listing (n : ℕ) (f : Tape) : Prop where
  range : ∀ i, i < n → f i < n
  inj : ∀ i, i < n → ∀ j, j < n → f i=f j → i=j

/-- A list of original indices in increasing (low part of key, original index) order. -/
structure OrderedAt (n : ℕ) (f x : Tape) (u : ℕ) : Prop extends Listing n f where
  lt : ∀ i, i < n → ∀ j, j < n → i < j →
    x (f i) % u < x (f j) % u ∨ x (f i) % u = x (f j) % u ∧ f i < f j

variable {n i j u k : ℕ} {f g x d : Tape}

theorem Listing.surj (h : Listing n f) (i : ℕ) (hi : i < n) :
    ∃ j, j < n ∧ f j = i := by
  let e : Fin n → Fin n := fun a => ⟨f a,h.range _ a.isLt⟩
  have he : Function.Injective e := fun a b h' =>
    Fin.ext (h.inj _ a.isLt _ b.isLt (congrArg Fin.val h'))
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective he ⟨i,hi⟩
  exact ⟨v,v.isLt,congrArg Fin.val hv⟩

def indices (n : ℕ) (f : Tape) := (List.range n).map f

@[simp] theorem indices_length (n : ℕ) (f : Tape) : (indices n f).length = n := by
  simp [indices]

theorem Listing.perm (h : Listing n f) : (indices n f).Perm (List.range n) := by
  have hd : (indices n f).Nodup :=
    List.Nodup.map_on (fun a ha b hb => h.inj a (List.mem_range.mp ha) b
      (List.mem_range.mp hb)) List.nodup_range
  rw [List.perm_ext_iff_of_nodup hd List.nodup_range]
  intro a
  simp only [indices,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,hi,e⟩ => e ▸ h.range _ hi,h.surj a⟩

theorem index_get (h : i < n) : (indices n f)[i]?.getD 0 = f i := by
  simp [indices,List.getElem?_range h]

theorem Listing.inverse (h : Listing n f) (hg : ∀ i, i < n → g (f i) = i) :
    Listing n g := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := h.surj i hi
    rwa [hg j hj]
  · intro i hi j hj e
    obtain ⟨a,ha,rfl⟩ := h.surj i hi
    obtain ⟨b,hb,rfl⟩ := h.surj j hj
    rw [hg _ ha,hg _ hb] at e
    rw [e]

theorem first_order (h : ∀ i, i < n → f i = i) (x : Tape) :
    OrderedAt n f x 1 := by
  refine ⟨⟨fun i hi => by rwa [h i hi],?_⟩,?_⟩
  · intro i hi j hj
    rw [h _ hi,h _ hj]
    exact id
  · intro i hi j hj hij
    simp [h _ hi,h _ hj,hij,Nat.mod_one]

theorem OrderedAt.invert (h : OrderedAt n f x u)
    (hu : ∀ i, i < n → x i < u) (hg : ∀ i, i < n → g (f i) = i)
    (hi : i < n) (hj : j < n) (hij : i < j) : g j < g i ↔ x j < x i := by
  obtain ⟨a,ha,rfl⟩ := h.surj i hi
  obtain ⟨b,hb,rfl⟩ := h.surj j hj
  rw [hg _ ha,hg _ hb]
  rcases lt_trichotomy a b with e|e|e
  · have := h.lt a ha b hb e
    rw [Nat.mod_eq_of_lt (hu _ hi), Nat.mod_eq_of_lt (hu _ hj)] at this
    omega
  · subst b; omega
  have := h.lt b hb a ha e
  rw [Nat.mod_eq_of_lt (hu _ hi), Nat.mod_eq_of_lt (hu _ hj)] at this
  omega

theorem OrderedAt.inversions {xs : List ℕ} (h : OrderedAt xs.length f (start xs 0) u)
    (hu : ∀ i, i < xs.length → start xs 0 i < u)
    (hg : ∀ i, i < xs.length → g (f i) = i) :
    Inv.inversions (indices xs.length g) = Inv.inversions xs := by
  simp only [Inv.inversions,indices_length]
  apply total_congr
  intro i hi
  apply total_congr
  intro j hj
  rw [index_get hi,index_get hj]
  by_cases e : i < j
  · simp only [h.invert hu hg hi hj e]
    simp [start]
  simp [e]

end Fast.Tab
