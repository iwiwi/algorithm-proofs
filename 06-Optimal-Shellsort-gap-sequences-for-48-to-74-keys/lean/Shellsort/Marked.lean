module

public import Shellsort.Prefix

/-!
# Threshold sets after a pass

At each threshold the marked keys are exactly the corresponding chain
prefixes. The one new key goes to the last occupied position.
-/

@[expose] public section
namespace Shellsort.Rank

variable {M N : Mark} {h r p q t : Nat} {x : List Nat}

def Agree (M N : Mark) := ∀ j < 48, M j = N j

theorem mass_congr (h : Agree M N) (ps : List Nat) (hp : ∀ j ∈ ps, j < 48) :
    mass M ps = mass N ps := by
  unfold mass
  exact congrArg List.length (List.filter_congr fun j hj => h j (hp j hj))

theorem mass_add (hx : Input 48 x) (hp : p < 48) (ht : key x p = t)
    (l : List Nat) (hl : l.Nodup) (hu : ∀ j ∈ l, j < 48) :
    mass (below x (t+1)) l = mass (below x t) l + if p ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := changes hx hp ht (hu a (by simp))
    have hnd := List.nodup_cons.mp hl
    have hh := ih hnd.2 (by grind)
    unfold mass at *
    by_cases h : a = p
    · subst a
      simp [below,ht,hnd.1] at hh ⊢
      exact hh
    · rw [List.filter_cons,List.filter_cons,ha]
      simp [h,Ne.symm h]
      split <;> simp [hh,Nat.add_right_comm]

theorem counts_congr (he : Agree M N) (hh : 0 < h) (hr : r < h) :
    counts h M r = counts h N r :=
  mass_congr he _ (fun _ hj => ((mem_positions hh hr).mp hj).1)

theorem fee_congr (he : Agree M N) (hh : 0 < h) (hp : p < 48) : fee h M p = fee h N p := by
  have hm := mass_congr he (positions p h (p%h)) (fun j hj =>
    Nat.lt_trans ((mem_positions hh (Nat.mod_lt p hh)).mp hj).1 hp)
  rw [fee,fee,loss,loss,hm]

theorem count_stride (hx : Input 48 x) (t h r : Nat) :
    counts h (below x t) r = rankOf t (stride x h r) := by
  rw [counts,←rank_map,←length48 hx]
  rfl

theorem sorted_prefix (t : Nat) (l : List Nat) (hs : l.Pairwise (· ≤ ·))
    (j : Nat) (hj : j < l.length) :
    key l j < t ↔ j < rankOf t l := by
  induction l generalizing j with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hs
    by_cases h : a < t
    · cases j with
      | zero => simp [key,rankOf,h]
      | succ j =>
        change key l j < t ↔ _
        simpa [rankOf,h] using ih hs j (Nat.lt_of_succ_lt_succ hj)
    · have hno : ∀ z ∈ l, ¬ z < t := fun z hz => Nat.not_lt.mpr (Nat.le_trans
        (Nat.le_of_not_lt h) (ha z hz))
      have hz : rankOf t (a::l) = 0 := by
        simp [rankOf,h,List.filter_eq_nil_iff.mpr (by simpa using hno :
          ∀ z ∈ l, ¬ decide (z < t) = true)]
      have hkey : key (a::l) j ∈ a::l := by
        simp only [key,List.getElem?_eq_getElem hj,Option.getD_some]
        exact List.getElem_mem _
      rw [hz]
      rcases List.mem_cons.mp hkey with hkey|hkey
      · simp [hkey,h]
      · simp [hno _ hkey]

theorem at_stride (x : List Nat) (hp : p < x.length) (hh : 0 < h) :
    key (stride x h (p%h)) (p/h) = key x p := by
  have hj : p/h < (positions x.length h (p%h)).length := by
    rw [pos_len,positions_lt hh,Nat.mod_add_div]
    exact hp
  rw [stride_key x hj,Nat.mod_add_div]

theorem image (hx : Input 48 x) (hh : 0 < h) (t : Nat) :
    Agree (below (pass x h).1 t) (packed h (counts h (below x t))) := by
  intro j hj
  have hr := Nat.mod_lt j hh
  have hj' : j < (pass x h).1.length := by rwa [pass_length,length48 hx]
  have he := at_stride _ hj' hh
  rw [pass_row x hh hr] at he
  have hpos : j/h < (chain (stride x h (j%h))).1.length := by
    rw [(chain_perm _).length_eq,stride_length,positions_lt hh,Nat.mod_add_div,length48 hx]
    exact hj
  unfold below packed
  rw [←he]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  rw [sorted_prefix _ _ (chain_info _).1 _ hpos,rank_perm t (chain_perm _)]
  exact (congrArg (fun k => j/h < k) (count_stride hx t h (j%h)).symm).to_iff

theorem moves (hx : Input 48 x) (hh : 0 < h) (hn : h ≤ 48)
    (hp : p < 48) (ht : key x p = t) :
    let q := tip h (counts h (below x (t+1))) (p%h)
    q < 48 ∧ key (pass x h).1 q = t := by
  let r := p%h
  let c := counts h (below x (t+1)) r
  let j := tip h (counts h (below x (t+1))) r
  have hr : r < h := Nat.mod_lt _ hh
  have hj : j < 48 := tip_lt (fits_counts _ _) hh hn hr
  have hc : c = counts h (below x t) r + 1 := by
    have he := mass_add hx hp ht (positions 48 h r) (positions_nodup _ _ hh)
      (fun _ hj => ((mem_positions hh hr).mp hj).1)
    rw [ite_eq_left ((mem_positions hh hr).mpr ⟨hp,rfl⟩)] at he
    exact he
  have ha := image hx hh (t+1) j hj
  have hb := image hx hh t j hj
  have hdiv : j/h = c-1 := by
    unfold j tip
    rw [Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt hr,Nat.zero_add]
  have hmod : j%h = r := by
    unfold j tip
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  simp only [packed,hdiv,hmod] at ha hb
  have he : below (pass x h).1 (t+1) j = true := by
    rw [ha]; exact decide_eq_true (show c-1<c by omega)
  have hf : below (pass x h).1 t j = false := by
    rw [hb]; exact decide_eq_false (by omega)
  simp only [below,decide_eq_true_iff,decide_eq_false_iff_not] at he hf
  exact ⟨hj,show key (pass x h).1 j = t by omega⟩

end Shellsort.Rank
