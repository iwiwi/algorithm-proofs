module

public import Convolution.Heavy.Center

@[expose] public section
set_option autoImplicit false

/-! Keep every distant entry and one representative for each of the
five possible values near the center. This preserves the whole set
of values. The output size is charged to permanent deletions. -/

namespace MSSC.Heavy

def shifts : List Int := [-2,-1,0,1,2]

def near (a b : Int) := decide (a-b ∈ shifts)

theorem near_iff {a b : Int} : near a b ↔ b-2 ≤ a ∧ a ≤ b+2 := by simp [near,shifts]; omega

variable {A : Type} {v : A → Int} {l : List A} {m b : Int} {w : Nat}

def distant (l : List A) (v : A → Int) (b : Int) :=
  l.filter fun a => !near (v a) b

def sectionAt (l : List A) (v : A → Int) (b d : Int) :=
  (l.filter fun a => decide (v a=b+d)).take 1

def shrink (l : List A) (v : A → Int) (b : Int) :=
  distant l v b ++ shifts.flatMap (sectionAt l v b)

theorem contained {a : A} (h : a ∈ shrink l v b) : a ∈ l := by
  rcases List.mem_append.mp h with hm|hm
  · exact (List.mem_filter.mp hm).1
  · obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hm
    exact (List.mem_filter.mp (List.mem_of_mem_take he)).1

theorem same {a : A} (ha : a ∈ l) (v : A → Int) (b : Int) :
    ∃ t ∈ shrink l v b, v t = v a := by
  by_cases h : v a-b ∈ shifts
  · let f t := decide (v t=b+(v a-b))
    have hv : a ∈ l.filter f := List.mem_filter.mpr ⟨ha,decide_eq_true (by omega)⟩
    have hp : ∃ t ∈ (l.filter f).take 1, t ∈ l.filter f := by
      cases e : l.filter f with
      | nil => rw [e] at hv; contradiction
      | cons u r => exact ⟨u,by simp,by simp⟩
    obtain ⟨t,ht,hf⟩ := hp
    have he := of_decide_eq_true (List.mem_filter.mp hf).2
    exact ⟨t,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,h,ht⟩)),by omega⟩
  · exact ⟨a,List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ha,by simp [near,h]⟩)),rfl⟩

theorem few_distant (h : close m b) (l : List A) (v : A → Int) :
    (distant l v b).length ≤ losses l v m := by
  rw [distant,length_by_hits]
  apply mass_le
  intro a _
  by_cases g : good m (v a)
  · have hx : near (v a) b := near_iff.mpr (by rw [good_iff] at g; unfold close at h; omega)
    simp [hx,hit]
  · simp [show good m (v a)=false from Bool.eq_false_iff.mpr g,hit]
    split <;> decide

theorem extent (l : List A) (v : A → Int) (b : Int) :
    (shrink l v b).length ≤ (distant l v b).length + 5 := by
  rw [shrink,List.length_append,length_bind]
  apply Nat.add_le_add_left
  exact mass_bound (b:=1) fun _ _ => List.length_take_le ..

theorem shrink_size (hm : m.natAbs ≤ 2^(w+2))
    (hb : ∀ a ∈ l, (v a).natAbs ≤ 2^(w+2)) (d : A) :
    (shrink l v (center w l v d)).length ≤ 16*losses l v m + (keys w).length + 5 := by
  apply Nat.le_trans (extent ..)
  apply Nat.add_le_add_right
  by_cases h : (keys w).length ≤ l.length ∧ 16*losses l v m < l.length
  · have := few_distant (central h.1 h.2 hm hb d) l v
    omega
  · exact Nat.le_trans (List.length_filter_le ..) (by omega)

end MSSC.Heavy
