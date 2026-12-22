module

public import RangeMode.FiberBarrier

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

def mask (t : Nat) (J : Bag) := word t id J

theorem mask_lt {t : Nat} {J : Bag} (hu : ∀ i ∈ J, i < t) : mask t J < t^J.length := by
  unfold mask
  induction J with
  | nil => exact Nat.zero_lt_one
  | cons j J ih =>
    rw [List.length_cons,Nat.pow_succ,word]
    exact pair_lt (ih (fun _ hi => hu _ (List.mem_cons_of_mem _ hi))) (hu j (by simp))

theorem mask_eq {t : Nat} {J K : Bag} (hu : ∀ i ∈ J, i < t) (hv : ∀ i ∈ K, i < t)
    (hl : J.length=K.length) (he : mask t J = mask t K) : J=K := by
  unfold mask at he
  induction J generalizing K with
  | nil => simpa using hl.symm
  | cons j J ih =>
    cases K with
    | nil => simp at hl
    | cons k K =>
      have hj := hu j (by simp); have hk := hv k (by simp)
      rw [word,word] at he
      have hh : j=k := by
        have ha := congrArg (fun v => v%t) he
        simpa only [id_eq,pair_snd hj,pair_snd hk] using ha
      have hs : word t id J = word t id K := by
        have ha := congrArg (fun v => v/t) he
        simpa only [id_eq,pair_fst hj,pair_fst hk] using ha
      rw [hh,ih (fun _ hi => hu _ (List.mem_cons_of_mem _ hi))
        (fun _ hi => hv _ (List.mem_cons_of_mem _ hi)) (Nat.succ.inj hl) hs]

def surviving (t : Nat) (J : Bag) := (List.range t).filter fun i => !(decide (i ∈ J))

structure Legal (t s : Nat) (J : Bag) : Prop where
  len : J.length=s
  inc : J.Pairwise (· < ·)
  bound : ∀ j ∈ J, j < t

theorem remaining {t s : Nat} {J : Bag} (h : Legal t s J) :
    (surviving t J).length = t-s := by
  have hh := halves (List.range t) (fun i => decide (i ∈ J))
  let A := (List.range t).filter fun i => decide (i ∈ J)
  change A.length+(surviving t J).length = _ at hh
  have hl : A.length = J.length := by
    apply Nat.le_antisymm
    · exact count_sub (List.Nodup.sublist List.filter_sublist List.nodup_range)
        (fun _ hg => of_decide_eq_true (List.mem_filter.mp hg).2)
    · exact count_sub (h.inc.imp Nat.ne_of_lt)
        (fun i hg => List.mem_filter.mpr ⟨List.mem_range.mpr (h.bound _ hg),decide_eq_true hg⟩)
  rw [hl,h.len,List.length_range] at hh
  omega

end RangeMode.Fiber
