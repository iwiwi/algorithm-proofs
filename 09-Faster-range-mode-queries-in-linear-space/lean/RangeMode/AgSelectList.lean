module

public import RangeMode.AgVoteBuilder

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Deep Probe

def positionsOf (n : Nat) (S : Deep.Mask) := (List.range n).filter S

theorem beyond_list {xs : List Nat} {j : Nat} (h : xs.length≤j) : nth xs j=0 := by
  simp [nth,List.getElem?_eq_none h]

theorem whereAt_eq (n : Nat) (S : Deep.Mask) (r : Nat) :
    whereAt n S r=nth (positionsOf n S) r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : (positionsOf n S).length=Deep.weight n S := Sift.list_count _ _
    have hr : positionsOf (n+1) S=positionsOf n S++(if S n then [n] else []) := by
      simp only [positionsOf,List.range_succ,List.filter_append,List.filter_cons,List.filter_nil]
    rw [hr]
    by_cases hh : S n ∧ Deep.weight n S=r
    · rw [ite_eq_left hh.1,←hh.2,whereAt_ok (Nat.lt_succ_self n) hh.1,←hw,nth_last]
    have he : whereAt (n+1) S r=whereAt n S r := by
      unfold whereAt
      rw [Directory.champion]
      simp only [bit,Bool.and_eq_true,decide_eq_true_eq,ite_eq_right hh,Nat.not_lt_zero,ite_false]
    rw [he,ih]
    split
    · by_cases hs : r<(positionsOf n S).length
      · simp [nth,List.getElem?_append_left hs]
      have hh' : (positionsOf n S).length < r := by
        rename_i hn
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hs) (fun h => hh ⟨hn,hw.symm.trans h⟩)
      rw [beyond_list (by omega : (positionsOf n S).length≤r),
        beyond_list (show (positionsOf n S++[n]).length≤r by
          rw [List.length_append,List.length_singleton]; exact hh')]
    rw [List.append_nil]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n m x s : I → Nat} {S : I → Deep.Mask} {v : I → List Nat}

theorem RandomList.padded (p : RandomList e v) (hx : Know e x) :
    Know e (fun i => nth (v i) (x i)) := by
  apply Know.casesLE p.1 hx
  · apply (Know.zero _).congr; exact fun i => (beyond_list i.property).symm
  exact (p.pull (e.on_refines _)).cell (hx.cut _) (fun i => i.property)

structure Bits (e : Env I) (n : I → Nat) (S : I → Deep.Mask) : Prop where
  get : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat},
    Refines e g f → Know g x → (∀ i, x i<n (f i)) → Flag g (fun i => S (f i) (x i))

theorem Bits.pull (p : Bits e n S) (hf : Refines e g f) :
    Bits g (fun i => n (f i)) (fun i => S (f i)) :=
  ⟨fun hh hx hi => p.get (hf.trans hh) hx hi⟩

theorem Bits.select (p : Bits e n S) (hn : Know e n) (s : I → Nat) :
    Produces e (fun i => positionsOf (n i) (S i)) n s :=
  ((RandomList.naturals hn).filter (p:=S) (s:=s)
    (fun hf hx hi => p.get hf hx (fun i => List.mem_range.mp (hi i)))).mono
    (fun _ => Nat.le_of_eq List.length_range)

theorem Bits.whereAt (p : Bits e n S) (hn : Know e n) (hm : Know e m) :
    Writes e m (fun i r => (Deep.whereAt (n i) (S i) r : Int))
      (fun i => n i+m i) (fun i => 2*n i+1) := by
  have hp := p.select hn (fun _ => 0)
  have hh i : (positionsOf (n i) (S i)).length≤n i :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  apply (Writes.mono hp (u:=fun i => n i+m i) (fun _ => Nat.le_add_right ..)).usingTable
    (b:=fun _ => 0)
  · intro i; have := hh i; dsimp only; omega
  · intro i; have := hh i; dsimp only; omega
  · exact fun i => Nat.le_trans (hh i) (Nat.le_add_right ..)
  · exact fun _ => Nat.le_add_left ..
  intro J g f hf hc
  apply (Writes.constant (r:=fun i => Deep.whereAt (n (f i)) (S (f i))) (hm.pull hf) _).mono
    (fun _ => Nat.le_add_left ..)
  exact ⟨fun hg hr _ => ((hc.list.pull hg).padded hr).congr (fun _ => (whereAt_eq ..).symm)⟩

end RangeMode.AG
