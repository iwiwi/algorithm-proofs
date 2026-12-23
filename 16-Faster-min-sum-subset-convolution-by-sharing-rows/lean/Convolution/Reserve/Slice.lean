module

public import Convolution.Reserve.Jobs

@[expose] public section
set_option autoImplicit false

/-! Give each pass a contiguous slice of a list. Generate the whole
list with its indices, compute the stride once, then filter. -/

namespace MSSC.Reserve

section
variable {A : Type} {l : List A} {j n : Nat} {z : A}

def stride (n : Nat) (l : List A) := l.length / passes n + 1
def numbered (l : List A) := (List.range l.length).zip l
def share (n j : Nat) (l : List A) :=
  ((numbered l).filter fun p => decide (p.1 / stride n l = j)).map Prod.snd

theorem subset (h : z ∈ share n j l) : z ∈ l := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (List.mem_filter.mp hu).1).2

theorem assigned (n : Nat) (h : z ∈ l) : ∃ j < passes n, z ∈ share n j l := by
  have hl : (numbered l).map Prod.snd = l := List.map_snd_zip (by simp)
  obtain ⟨u,hu,hz⟩ := List.mem_map.mp (show z ∈ (numbered l).map Prod.snd by rw [hl];exact h)
  refine ⟨u.1 / stride n l,?_,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp⟩,hz⟩⟩
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  exact Nat.lt_trans (List.mem_range.mp (List.of_mem_zip hu).1) (cover_lower _ (Nat.succ_pos _))

theorem size_share (n j : Nat) (l : List A) : (share n j l).length ≤ stride n l := by
  let v := (numbered l).filter fun p => decide (p.1 / stride n l=j)
  have h : ((numbered l).map Prod.fst).Nodup := by
    rw [numbered,List.map_fst_zip (by simp)]
    exact List.nodup_range
  have hv : (v.map Prod.fst).Nodup := h.sublist (List.Sublist.map _ (List.filter_sublist ..))
  suffices (v.map Prod.fst).length ≤ (List.range' (j*stride n l) (stride n l)).length by
    simpa only [share,List.length_map,List.length_range',v] using this
  apply hv.length_le_of_subset
  intro k hk
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hk
  have e : u.1 / stride n l = j := of_decide_eq_true (List.mem_filter.mp hu).2
  apply List.mem_range'.mpr
  refine ⟨u.1 % stride n l,Nat.mod_lt _ (Nat.succ_pos _),?_⟩
  rw [← e,Nat.mul_comm _ (stride n l),Nat.one_mul,Nat.div_add_mod]

theorem small_share {m : Nat} (h : l.length ≤ m*passes n) (j : Nat) :
    (share n j l).length ≤ m+1 :=
  Nat.le_trans (size_share ..) (Nat.succ_le_succ (Nat.div_le_of_le_mul
    (Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm ..)))))

theorem joined_share {b : Nat} (h : l.length*b ≤ passWork n*passes n) (j : Nat) :
    (share n j l).length*b ≤ passWork n+b := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (size_share ..))
  rw [stride,Nat.succ_mul]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_right _ (show 0 < passes n from Nat.succ_pos _)
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)) h

end

section
variable {I A B : Type} [Model A] [Model B] {n m j b : I → Nat} {x : I → A} {l : I → List B}

def passKnown (h : Param n x m) : Known n x (fun i => passes (m i)) :=
  ((h.power 2706927).div (h.power 2000000)).add (.nat _ 1)

theorem short_share [Sized B] (h : ShortRows n l) (m j : I → Nat) :
    ShortRows n (fun i => share (m i) (j i) (l i)) :=
  Small.reindex h (fun z : AtList (fun i => share (m i) (j i) (l i)) =>
    ⟨z.1,z.2.val,subset z.2.property⟩)

def shareWork (h : Batch n x l b) (hs : Small n b) (hm : Param n x m) (hj : Known n x j) :
    Batch n x (fun i => share (m i) (j i) (l i)) b := by
  let v i := (x i,(l i).length)
  have d := h.code.thenDo ((Work.length _).budget (h.count.add ((Poly.const 1).within _)))
  apply Batch.bind (((Fast.id x).work b).both d)
  have k := (Fast.id (n := n) v).snd.see (Small.ofWithin h.count hs)
  have g := (Batch.range k).grow h.count
  have z : Batch n v (fun i => numbered (l i)) b := by
    refine ⟨(g.code.both (h.attach _).code).thenDo ((Work.zip _ _).budget
      (g.count.add ((Poly.const 1).within _))),h.count.mono ?_⟩
    intro i; simp [numbered]
  let u i := numbered (l i)
  have hi : Known (fun t : AtList u => n t.1) (fun t => (v t.1,t.2.val)) (fun t => t.2.val.1) :=
    (Fast.id _).snd.fst.see ((k.small.reindex Sigma.fst).le fun t =>
      Nat.le_of_lt (List.mem_range.mp (List.of_mem_zip t.2.property).1))
  have t := (k.div ((passKnown hm).attach _)).add (.nat _ 1)
  exact (z.filter (f := fun i p => decide (p.1 / stride (m i) (l i)=j i))
    ((hi.div (t.member u)).eq ((hj.attach (fun i => (l i).length)).member u))).map
      (f := fun _ p => p.2) (Fast.id _).snd.snd

end
end MSSC.Reserve
