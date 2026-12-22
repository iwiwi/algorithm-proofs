module

public import RangeMode.DenseProduct

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

def which (a : Ref.Core) (P : Prefixes) (x : Fields) (m : Mem) (i j c : Nat) (r : Nat) :=
  x.key (col a c) (a.b.anchor j) (pair a.b.E (group a P x m i j c) r)

def candidate (a : Ref.Core) (P : Prefixes) (x : Fields) (m : Mem) (i j c : Nat) : Work Nat :=
  let f := which a P x m i j c
  let r := Directory.champion (fun r => score P i j (f r)) a.b.E
  ⟨f r,256+total a.b.groups (fun d => (probe a P x m i j c d).time+128) + 1024*a.b.E⟩

theorem rank_win {a : Ref.Core} {P : Prefixes} {x : Fields} {m : Mem} {i j c k : Nat}
    (h : Accurate a P x) (hj : j < a.b.Q) (hc : c < classes a)
    (hk : k < a.b.p.D)
    (hd : rank a.b.p.D (delta a P (col a c) (a.b.anchor j)) k / a.b.E = group a P x m i j c) :
    score P i j k ≤ score P i j (candidate a P x m i j c).val := by
  let u := rank a.b.p.D (delta a P (col a c) (a.b.anchor j)) k
  have he : which a P x m i j c (u%a.b.E) = k := by
    have hu := rank_eq hk (delta a P (col a c) (a.b.anchor j))
    rw [which,← hd]
    change x.key _ _ (pair a.b.E (u/a.b.E) (u%a.b.E)) = _
    rw [Rule.pair_eta,h.key _ (col_lt hc) _ (Frame.anchor_lt hj) _ hu.1]
    exact hu.2
  have hv := (Directory.champion_spec a.b.he
    (fun r => score P i j (which a P x m i j c r))).2 _ (Nat.mod_lt u a.b.he)
  rw [he] at hv
  exact hv

theorem selected {a : Ref.Core} {P : Prefixes} {x : Fields} {m : Mem} {i j k : Nat}
    (h : Accurate a P x) (hm : Agrees (area a) m (products a P))
    (hp : a.b.Monotone P) (hi : i < a.b.Q) (hj : j < a.b.Q) (hk : k < a.b.p.D)
    (hg : a.b.good P i j k) (hf : a.free P (a.b.anchor i) k = false) :
    ∃ c < classes a, score P i j k ≤ score P i j (candidate a P x m i j c).val := by
  let u := a.choice P (a.b.anchor i) k
  let z := a.shift P (a.b.anchor i) k
  let l := a.b.fine P i k
  let r := a.b.fine P j k
  let c := code a u z l r
  let v := delta a P u (a.b.anchor j)
  let d := rank a.b.p.D v k/a.b.E
  have hu : u < a.b.Z := (Ref.Core.assigned hf).1
  have hz : z < 4 := (Ref.Core.assigned hf).2.1
  have hl : l < a.b.R := (Frame.source_ok hp).below _ hi _ hk
  have hr : r < a.b.R := (Frame.source_ok hp).below _ hj _ hk
  have hc : c < classes a := pair_lt (pair_lt (pair_lt hu hz) hl) hr
  have hd : d < a.b.groups := (Nat.div_lt_iff_lt_mul a.b.he).mpr
    (by rw [a.b.split]; exact (rank_eq hk v).1)
  have he : matchAt a P c d i j k := (match_iff hu hz hl hr).mpr
    ⟨hg,hf,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hu',_,k',hk',he'⟩ := group_ok h hm hi hj hc hd ⟨k,hk,he⟩
  refine ⟨c,hc,?_⟩
  have heq : col a c = u := col_eq hz hl hr
  by_cases h' : d = group a P x m i j c
  · apply rank_win h hj hc hk; rw [heq]; exact h'
  obtain ⟨hg',hf',hu'',hz',hl',hr',hd'⟩ := (match_iff hu hz hl hr).mp he'
  have hlt : rank a.b.p.D v k < rank a.b.p.D v k' := by
    apply Nat.lt_of_not_ge; intro hx
    have hh : rank a.b.p.D v k'/a.b.E ≤ d := Nat.div_le_div_right hx
    change rank a.b.p.D v k'/a.b.E = group a P x m i j c at hd'
    omega
  apply Nat.le_trans (monotone_delta hp hk hk' hg hg' hf hf' hu''.symm hz'.symm hl'.symm hr'.symm
    (rank_mono hk hk' hlt))
  apply rank_win h hj hc hk'
  rw [heq]; exact hd'

end RangeMode.Dense
