module

public import Shellsort.Insertions

/-! Add one rank to a prefix. Only the price of that key is added. -/
@[expose] public section
namespace Shellsort.Rank

variable {x : List Nat} {t p q h : Nat}

theorem length48 (hx : Input 48 x) : x.length = 48 := hx.length_eq.trans List.length_range

theorem after (hx : Input 48 x) (hp : 0 < h) : Input 48 (pass x h).1 :=
  (pass_perm _ hp).trans hx

theorem rank_lt (hx : Input 48 x) (hp : p < 48) : key x p < 48 := by
  have h : p < x.length := by rwa [length48 hx]
  rw [key,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.mem_range.mp (hx.mem_iff.mp (List.getElem_mem _))

theorem exists_at (hx : Input 48 x) (ht : t < 48) : ∃ p < 48, key x p = t := by
  have hm := hx.mem_iff.mpr (List.mem_range.mpr ht)
  obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨p,by rwa [←length48 hx],by simp [key,List.getElem?_eq_getElem hp]⟩

theorem different_keys (hx : Input 48 x) (hp : p < 48) (hq : q < 48)
    (hn : p ≠ q) : key x p ≠ key x q := by
  rw [←length48 hx] at hp hq
  simp only [key,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,Option.getD_some]
  have hu := List.pairwise_iff_getElem.mp (hx.symm.nodup List.nodup_range)
  rcases Nat.lt_or_gt_of_ne hn with ht|ht
  · exact hu p q hp hq ht
  · exact Ne.symm (hu q p hq hp ht)

theorem changes (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) (hq : q < 48) :
    below x (t+1) q = (below x t q || decide (q = p)) := by
  by_cases h : q = p
  · simp [below,h,ht]
  have := different_keys hx hq hp h
  apply Bool.eq_iff_iff.mpr
  simp [below,h]
  omega

def accrued (x : List Nat) (t : Nat) (f : Nat → Nat) :=
  ((List.range 48).map fun j => if key x j < t then f j else 0).sum

def paid (x : List Nat) (h t : Nat) := accrued x t (price x h)
def lost (x : List Nat) (h t : Nat) := accrued x t (rebate x h)

@[simp] theorem accrued_zero (x : List Nat) (f : Nat → Nat) : accrued x 0 f = 0 := by
  have h (l : List Nat) : (l.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
    induction l <;> simp_all
  simp [accrued,h]

theorem accrued_full (hx : Input 48 x) (f : Nat → Nat) :
    accrued x 48 f = ((List.range 48).map f).sum := by
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    ite_eq_left (rank_lt hx (List.mem_range.mp hj)))

theorem accrued_add (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) (f : Nat → Nat) :
    accrued x (t+1) f = accrued x t f + f p := by
  let l := List.range 48
  let g : Nat → Nat → Nat := fun a j => if key x j < a then f j else 0
  have ha (a : Nat) :
      accrued x a f = g a p + ((l.erase p).map (g a)).sum := by
    have h : p ∈ l := List.mem_range.mpr hp
    exact ((List.perm_cons_erase h).map (g a)).sum_nat
  have he : (l.erase p).map (g (t+1)) = (l.erase p).map (g t) := by
    apply List.map_congr_left
    intro q hq
    have hn : q ≠ p := by
      intro eq
      exact (List.nodup_range (n:=48)).not_mem_erase (a:=p) (eq ▸ hq)
    have hne := different_keys hx (List.mem_range.mp (List.mem_of_mem_erase hq)) hp hn
    have ht' : key x q < t+1 ↔ key x q < t := by omega
    simp [g,ht']
  rw [ha,ha,he]
  simp [g,ht,Nat.add_comm]

theorem paid_add (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) :
    paid x h (t+1) = paid x h t + fee h (below x (t+1)) p := by
  rw [paid,accrued_add hx hp ht,price,ht]
  rfl

theorem lost_add (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) :
    lost x h (t+1) = lost x h t + loss h (below x (t+1)) p := by
  rw [lost,accrued_add hx hp ht,rebate,ht]
  rfl

theorem paid_full (hx : Input 48 x) (hh : 0 < h) :
    paid x h 48 = (pass x h).2 := by
  rw [paid,accrued_full hx,total _ hh,length48 hx]

theorem nine_full (hx : Input 48 x) :
    (pass x 9).2 + lost x 9 48 = 105 := by
  rw [total _ (by decide),length48 hx,lost,accrued_full hx]
  have he (ps : List Nat) :
      (ps.map (price x 9)).sum + (ps.map (rebate x 9)).sum =
        (ps.map (·/9)).sum := by
    induction ps with
    | nil => rfl
    | cons j ps ih =>
      have hl : rebate x 9 j ≤ j/9 := by
        let m := below x (key x j+1)
        have := mass_le m (positions j 9 (j%9))
        rw [earlier_length j (by decide)] at this
        exact Nat.le_trans (Nat.sub_le _ _) this
      have hf : price x 9 j = j/9 - rebate x 9 j := rfl
      simp only [List.map_cons,List.sum_cons,hf]
      omega
  rw [he]
  decide +kernel

end Shellsort.Rank
