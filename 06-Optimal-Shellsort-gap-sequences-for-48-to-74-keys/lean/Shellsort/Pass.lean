module

public import Shellsort.Model

/-! Indexing, and preservation of the elements in each residue class. -/

@[expose] public section
namespace Shellsort

variable {n h r i : Nat}

theorem positions_lt (hpos : 0 < h) :
    i < (n + (h - 1) - r) / h ↔ r + h * i < n := by
  rw [Nat.lt_div_iff_mul_lt hpos, Nat.mul_comm]
  omega

theorem mem_positions (hpos : 0 < h) (hr : r < h) :
    i ∈ positions n h r ↔ i < n ∧ i % h = r := by
  simp only [positions, List.mem_map, List.mem_range, positions_lt hpos]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨hj, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨i / h, by rwa [Nat.mod_add_div], Nat.mod_add_div i h⟩

theorem positions_nodup (n r : Nat) (hpos : 0 < h) :
    (positions n h r).Nodup := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp (fun hij =>
    Nat.ne_of_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hpos) _))

theorem layout (n : Nat) (hpos : 0 < h) :
    ((List.range h).flatMap (positions n h)).Perm (List.range n) := by
  have nd : ∀ (rs : List Nat), rs.Nodup → (∀ r ∈ rs, r < h) →
      (rs.flatMap (positions n h)).Nodup := by
    intro rs hrs hr
    induction rs with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp hrs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨positions_nodup n r hpos, ih ht (fun q hq => hr q (by simp [hq])), ?_⟩
      rintro a ha b hb rfl
      obtain ⟨s,hs,hb⟩ := List.mem_flatMap.mp hb
      have eq : r = s := ((mem_positions hpos (hr _ (by simp))).mp ha).2.symm.trans
        ((mem_positions hpos (hr s (by simp [hs]))).mp hb).2
      exact hn (eq ▸ hs)
  apply (List.perm_ext_iff_of_nodup
    (nd _ List.nodup_range (fun _ hi => List.mem_range.mp hi)) List.nodup_range).mpr
  intro j
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r,hr,hj⟩
    exact ((mem_positions hpos hr).mp hj).1
  · intro hj
    exact ⟨j%h, Nat.mod_lt _ hpos, (mem_positions hpos (Nat.mod_lt _ hpos)).mpr ⟨hj,rfl⟩⟩

theorem read_all (x : List Nat) :
    (List.range x.length).map (fun j => x[j]?.getD 0) = x := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

theorem decompose (x : List Nat) (hpos : 0 < h) :
    ((List.range h).flatMap (stride x h)).Perm x := by
  have p := (layout x.length hpos).map (fun j => x[j]?.getD 0)
  rw [List.map_flatMap, read_all] at p
  exact p

theorem back_perm (x : Nat) (ys : List Nat) :
    (back x ys).1.Perm (x :: ys) := by
  induction ys with
  | nil => exact .rfl
  | cons y ys ih =>
    simp only [back]
    split
    · exact (ih.cons y).trans (.swap _ _ _)
    · exact .rfl

theorem chain_perm (xs : List Nat) : (chain xs).1.Perm xs := by
  let step := fun (s : List Nat × Nat) (x : Nat) =>
    ((back x s.1).1, s.2 + (back x s.1).2)
  have aux (l : List Nat) (s : List Nat × Nat) :
      (l.foldl step s).1.Perm (l ++ s.1) := by
    induction l generalizing s with
    | nil => exact .rfl
    | cons x l ih =>
      refine (ih (step s x)).trans ?_
      refine (List.Perm.append_left l (back_perm x s.1)).trans ?_
      exact List.perm_middle
  have hl := aux xs ([], 0)
  rw [List.append_nil] at hl
  exact (List.reverse_perm _).trans hl

@[simp] theorem stride_length (x : List Nat) (h r : Nat) :
    (stride x h r).length = (x.length + (h - 1) - r) / h := by
  simp [stride, positions]

@[simp] theorem pass_length (x : List Nat) (h : Nat) :
    (pass x h).1.length = x.length := by simp [pass]

theorem pass_row (x : List Nat) (hpos : 0 < h) (hr : r < h) :
    stride (pass x h).1 h r = (chain (stride x h r)).1 := by
  apply List.ext_getElem
  · rw [(chain_perm _).length_eq, stride_length, stride_length, pass_length]
  intro j hj hj'
  have hindex : r + h*j < x.length := by
    rw [stride_length, pass_length, positions_lt hpos] at hj
    exact hj
  simp only [stride, positions, List.getElem_map, List.getElem_range]
  unfold pass
  simp only [List.getElem?_map, List.getElem?_range hindex, Option.map_some,
    Option.getD_some, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add,
    List.getElem?_range hr]
  exact congrArg (fun t : Option Nat => t.getD 0) (List.getElem?_eq_getElem hj')

theorem perm_rows {α β : Type} {f g : α → List β} (rs : List α)
    (hg : ∀ r ∈ rs, (f r).Perm (g r)) :
    (rs.flatMap f).Perm (rs.flatMap g) := by
  induction rs with
  | nil => exact .rfl
  | cons r rs ih =>
    exact (hg r (by simp)).append (ih (fun q hq => hg q (by simp [hq])))

theorem pass_perm (x : List Nat) (hpos : 0 < h) :
    (pass x h).1.Perm x := by
  refine (decompose _ hpos).symm.trans (List.Perm.trans ?_ (decompose _ hpos))
  refine perm_rows _ (fun r hr => ?_)
  rw [pass_row x hpos (List.mem_range.mp hr)]
  exact chain_perm _

theorem chain_min (xs : List Nat) : xs.length ≤ (chain xs).2 + 1 := by
  let step := fun (s : List Nat × Nat) (x : Nat) =>
    ((back x s.1).1, s.2 + (back x s.1).2)
  have aux (l : List Nat) (s : List Nat × Nat) (hs : s.1.length ≤ s.2 + 1) :
      l.length + s.1.length ≤ (l.foldl step s).2 + 1 := by
    induction l generalizing s with
    | nil => simpa using hs
    | cons x l ih =>
      have hl : (step s x).1.length = s.1.length + 1 := (back_perm x s.1).length_eq
      have hc : s.1.length ≤ (step s x).2 := by
        change s.1.length ≤ s.2 + (back x s.1).2
        cases ht : s.1 with
        | nil => simp
        | cons a as' =>
          rw [ht,List.length_cons] at hs
          simp only [List.length_cons,back]
          split <;> simp only <;> omega
      have hb := ih (step s x) (by omega)
      rw [List.length_cons,List.foldl_cons]
      omega
  exact aux xs ([],0) (by simp)

theorem pass_min (x : List Nat) {h : Nat} (hpos : 0 < h) :
    x.length - h ≤ (pass x h).2 := by
  have aux (rs : List Nat) :
      (rs.flatMap (stride x h)).length ≤
        ((rs.map fun r => chain (stride x h r)).map Prod.snd).sum + rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have := chain_min (stride x h r)
      simp only [List.flatMap_cons, List.length_append, List.map_cons,
        List.sum_cons, List.length_cons]
      omega
  have hb := aux (List.range h)
  rw [(decompose x hpos).length_eq, List.length_range] at hb
  exact Nat.sub_le_iff_le_add.mpr hb

end Shellsort
