module

public import RangeMode.FiberLayout
public import RangeMode.Rule

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Layout
noncomputable def panel (z : Layout) : Panel where
  t := z.t
  k := z.k
  l := z.t-z.s
  w := z.w
  n := z.slots
  C := z.entry
  hw := z.wp
  fiber := by
    intro x _ I hI hu
    obtain ⟨J,h₁,h₂,h₃⟩ := enough (Nat.add_sub_of_le z.fit) hI
    have hl : Legal z.t z.s J := ⟨h₁,h₂,fun _ h => (h₃ _ h).1⟩
    have hh (i : Nat) := z.label (lane z.k x i) (Nat.mod_lt _ z.kp)
    let y : Data := fun i => Classical.choose (hh i)
    have hy (i : Nat) : y i < z.u ∧ z.hit (lane z.k x i) (y i) :=
      Classical.choose_spec (hh i)
    have hb (i : Nat) : y i < z.u := (hy i).1
    have hm : z.Uses x (z.loc x J y) := ⟨J,y,hl,hb,fun i _ => (hy i).2,rfl⟩
    refine ⟨_,location x hl hb,?_,?_⟩
    · rw [entry,ite_eq_left hm]; split <;> simp
    · intro v _ hv i hi
      apply specific hl hb hv
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hu i hi),by
        have hn : i ∉ J := fun h => (h₃ _ h).2 hi; simp [hn]⟩

theorem barrier {z : Layout} (m : Lookup z.panel) {a : Nat}
    (ha : z.k ≤ 2^a) (hl : 3*(a*z.t)+1 < 2^(z.t-z.s+1)) :
    z.k^z.t ≤ 3*m.S := m.third ha hl

end Layout

namespace Shared
open Rule

def inserted (m x i j : Nat) :=
  let h := x/colSize m/(2^m)
  let u := x/colSize m%(2^m)
  let v := x%colSize m
  pair (4^(m+1)) (ins 2 h u i) (ins 4 h v j)

def uses (m x a : Nat) := ∃ i < 2, ∃ j < 3, inserted m x i j = a

theorem in_range {m x i j : Nat} (hx : x < privateCount m) (hi : i < 2) (hj : j < 3) :
    inserted m x i j < common m := by
  have hs : 0 < colSize m := Nat.pow_pos (by decide)
  have hu : 0 < 2^m := Nat.pow_pos (by decide)
  have hh : x/colSize m/(2^m) < m+1 :=
    (Nat.div_lt_iff_lt_mul hu).mpr ((Nat.div_lt_iff_lt_mul hs).mpr hx)
  exact pair_lt (ins_lt hi (Nat.le_of_lt_succ hh) (Nat.mod_lt _ hu))
    (ins_lt (by omega : j < 4) (Nat.le_of_lt_succ hh) (Nat.mod_lt _ hs))

theorem unique {m x i j a b : Nat} (hx : x < privateCount m) (hi : i < 2) (hj : j < 3)
    (ha : a < 2) (hb : b < 3) (he : inserted m x i j = inserted m x a b) :
    i=a ∧ j=b := by
  have hs : 0 < colSize m := Nat.pow_pos (by decide)
  have hu : 0 < 2^m := Nat.pow_pos (by decide)
  have hh : x/colSize m/(2^m) < m+1 :=
    (Nat.div_lt_iff_lt_mul hu).mpr ((Nat.div_lt_iff_lt_mul hs).mpr hx)
  have hv {u : Nat} (h : u < 3) : ins 4 (x/colSize m/(2^m)) (x%colSize m) u < 4^(m+1) := ins_lt (by omega : u < 4) (Nat.le_of_lt_succ hh) (Nat.mod_lt x hs)
  have h₁ := congrArg (fun u => get 2 (x/colSize m/(2^m)) (u/4^(m+1))) he
  have h₂ := congrArg (fun u => get 4 (x/colSize m/(2^m)) (u%4^(m+1))) he
  dsimp only [inserted] at h₁ h₂
  rw [pair_fst (hv hj),pair_fst (hv hb),get_ins hi,get_ins ha] at h₁
  rw [pair_snd (hv hj),pair_snd (hv hb),
    get_ins (by omega : j < 4),get_ins (by omega : b < 4)] at h₂
  exact ⟨h₁,h₂⟩

end Shared

end RangeMode.Fiber
