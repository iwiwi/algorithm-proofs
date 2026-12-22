module

public import RangeMode.ClipIndex

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Index

theorem lookup_ok {z : Index} {l : Items} {a : Mem} {e u s : Nat}
    (hm : Agrees z.store a (z.fill l)) (he : e ≤ 5*z.r) (hu : u ≤ 5*z.r) (hs : s < z.seeds) :
    Agrees (z.tile e u).box.size (z.lookup a e u s) ((z.tile e u).map l s).table :=
  fun _ hi => pack_at (pack_at (pack_at (right_part (right_part hm)) (Nat.lt_succ_of_le he))
    (Nat.lt_succ_of_le hu)) hs _ (Nat.lt_of_lt_of_le hi (z.tile e u).size)

theorem ready {z : Index} {l r f : Items} {a b v : Mem} {s : Nat}
    (ha : Agrees z.store a (z.fill l)) (hb : Agrees z.store b (z.fill r))
    (hv : Agrees (z.short f s) v (z.compact f s))
    (hl : z.small l) (hr : z.small r) (hf : z.small f) (hs : s < z.seeds) :
    let e := max (z.e l.n) (z.e r.n)
    (z.tileAt l r f).Ready l r f s (z.atSeed a e s) (z.atSeed b e s)
      (z.lookup a e (z.e f.n) s) (view v 1) (view a z.words) := by
  have he := Nat.max_le.mpr ⟨Atlas.e_le hl,Atlas.e_le hr⟩
  exact ⟨⟨lookup_ok ha he (Atlas.e_le hf) hs,right_part hv,left_part (right_part ha)⟩,
    Atlas.atSeed_ok (left_part ha) he hs,Atlas.atSeed_ok (left_part hb) he hs,Atlas.left hl hr⟩

def quote (z : Index) (l r f : Items) (s : Nat) :=
  256*z.t+(z.tileAt l r f).bill l r f s

theorem run_ok {z : Index} {l r f : Items} {a b v : Mem} {s : Nat}
    (ha : Agrees z.store a (z.fill l)) (hb : Agrees z.store b (z.fill r))
    (hv : Agrees (z.short f s) v (z.compact f s))
    (hl : z.small l) (hr : z.small r) (hf : z.small f) (hs : s < z.seeds) (g : Vec) :
    let y := z.run a b v s g
    z.t*y.time ≤ 16384*z.quote l r f s ∧
    ∀ k < l.n, r.has (l.token k) → f.has (l.token k) → g (l.key k) ≤ g y.val := by
  have hh := ready ha hb hv hl hr hf hs
  have he : Atlas.selectE a b = max (z.e l.n) (z.e r.n) := by
    rw [Atlas.selectE,left_part (left_part ha) _ (by decide),
      left_part (left_part hb) _ (by decide)]; rfl
  have hu : (v 0).toNat = z.e f.n := by rw [left_part hv _ (by decide)]; rfl
  simp only [run,he,hu,Work.charge]
  have hcost : z.t*(z.point a b v s (max (z.e l.n) (z.e r.n)) (z.e f.n) g).time ≤
      16384*(z.tileAt l r f).bill l r f s := hh.cost g
  refine ⟨?_,fun _ hk hi hx => hh.score g hk hi hx⟩
  rw [Nat.mul_add,quote,Nat.mul_add 16384]
  exact Nat.add_le_add (by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_left _ (by decide)) hcost

end Index

end RangeMode.Clip
