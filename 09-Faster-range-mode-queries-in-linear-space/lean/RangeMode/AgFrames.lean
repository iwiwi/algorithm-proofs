module

public import RangeMode.AgDynamic

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

abbrev Rows := Nat → List Nat

def chain (v : Rows) (j : Nat) := (List.range j).flatMap fun k => recode (v k)
def place (n : Nat) (v : Rows) (j : Nat) := n+(chain v j).length
def frame (n : Nat) (v : Rows) (j : Nat) :=
  (List.range j).map (place n v) ++ List.replicate (n-j) 0 ++ chain v j
def bundle (n : Nat) (v : Rows) := frame n v n

variable {j k n : Nat} {v : Rows}

theorem chain_succ (v : Rows) (j : Nat) :
    chain v (j+1)=chain v j ++ recode (v j) := by
  simp [chain,List.range_succ]

theorem chain_length (v : Rows) (j : Nat) :
    (chain v j).length = j + total j (fun k => (v k).length) := by
  induction j with
  | zero => simp [chain,total]
  | succ j ih =>
    rw [chain_succ,List.length_append,ih]
    simp only [recode,List.length_cons,total]
    omega

theorem frame_length (hj : j≤n) : (frame n v j).length=place n v j := by
  simp [frame,place]
  omega

theorem frame_zero (n : Nat) (v : Rows) : frame n v 0=List.replicate n 0 := by
  simp [frame,chain]

theorem bundle_length (n : Nat) (v : Rows) :
    (bundle n v).length = 2*n + total n (fun k => (v k).length) := by
  rw [bundle,frame_length (Nat.le_refl _),place,chain_length]; omega

theorem place_succ (n : Nat) (v : Rows) (j : Nat) :
    place n v (j+1) = place n v j + ((v j).length+1) := by
  simp [place,chain_succ,recode,Nat.add_assoc]

theorem place_le (n : Nat) (v : Rows) (h : k≤j) :
    place n v k≤place n v j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [place_succ]; omega

theorem frame_pointer (hk : k<j) : nth (frame n v j) k=place n v k := by
  unfold frame
  have hl : k<((List.range j).map (place n v)).length := by simpa using hk
  rw [List.append_assoc,nth_in (by rw [List.length_append]; omega),
    List.getElem_append_left hl,List.getElem_map,List.getElem_range]

theorem chain_prefix (v : Rows) (h : k≤j) : ∃ xs, chain v j=chain v k ++ xs := by
  induction h with
  | refl => exact ⟨[],by simp⟩
  | step _ ih =>
    obtain ⟨xs,he⟩ := ih
    rw [chain_succ,he,List.append_assoc]
    exact ⟨_,rfl⟩

theorem frame_read (hk : k<j) (hj : j≤n) {i : Nat} (hi : i<(v k).length+1) :
    nth (frame n v j) (place n v k+i) = nth (recode (v k)) i := by
  have hy : ((List.range j).map (place n v) ++ List.replicate (n-j) 0).length = n := by
    simp; omega
  obtain ⟨xs,hx⟩ := chain_prefix v hk
  rw [chain_succ,List.append_assoc] at hx
  unfold frame
  rw [hx,←List.append_assoc]
  generalize he : (List.range j).map (place n v) ++ List.replicate (n-j) 0 ++ chain v k = ys
  have hh : ys.length=place n v k := by rw [←he,List.length_append,hy]; rfl
  have hi' : i<(recode (v k)).length := hi
  unfold nth
  rw [List.getElem?_append_right (by omega),hh,Nat.add_sub_cancel_left,
    List.getElem?_append_left hi']

theorem frame_step (hj : j<n) :
    frame n v (j+1) = (frame n v j).set j (place n v j) ++ recode (v j) := by
  have hr : n-j=n-(j+1)+1 := by omega
  simp only [frame,List.range_succ,List.map_append,List.map_singleton,chain_succ,hr,
    List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append]
  rw [List.set_append_right _ _ (by simp)]
  simp

end RangeMode.AG
