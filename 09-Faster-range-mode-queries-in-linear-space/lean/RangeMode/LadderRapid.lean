module

public import RangeMode.LadderGrowth

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Base

def menus (p : Base) (P : Prefixes) : Mem :=
  pack p.B (fun g r => whereAt p.d (p.b.rapid P g) r)

theorem rapid_size (p : Base) (A : List Nat) (g : Nat) :
    weight p.d (p.b.rapid (p.matrix A) g) ≤ p.B := by
  have hg := p.growth A (Nat.mul_le_mul_right p.b.M (Nat.le_succ g))
  rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hg
  apply Nat.le_of_mul_le_mul_left _ p.b.hm
  apply Nat.le_trans _ hg
  rw [weight,← total_scale]
  apply total_le
  intro k _
  simp only [bit,Frame.rapid,Frame.active,score,Nat.succ_mul g,
    Bool.not_eq_true',decide_eq_false_iff_not]
  split
  · rw [Nat.mul_one]; omega
  · rw [Nat.mul_zero]; omega

theorem menu_correct {p : Base} {A : List Nat} {i : Nat} {mem : Mem}
    (hm : Agrees (p.b.p.G*p.B) mem (p.menus (p.matrix A))) (hi : i < p.b.Q) :
    (∀ r < p.B, p.b.menuGet p.B mem i r < p.b.Q) ∧
    (∀ k < p.d, p.b.active (p.matrix A) (p.b.anchor i) k = false →
      ∃ r < p.B, p.b.menuGet p.B mem i r = k) := by
  have hx (r : Nat) (hr : r < p.B) :
      p.b.menuGet p.B mem i r = whereAt p.d (p.b.rapid (p.matrix A) (p.b.anchor i)) r := by
    rw [Frame.menuGet,pack_at hm (Frame.anchor_lt hi) r hr]; rfl
  constructor
  · intro r hr; rw [hx r hr]
    exact Nat.lt_of_lt_of_le (Directory.champion_spec p.dp _).1 p.dq
  · intro k hk hn
    have hs : p.b.rapid (p.matrix A) (p.b.anchor i) k := by simp [Frame.rapid,hn]
    have hr := Nat.lt_of_lt_of_le (weight_strict hk hs) (p.rapid_size A (p.b.anchor i))
    exact ⟨_,hr,(hx _ hr).trans (whereAt_ok hk hs)⟩

def keyMem (p : Base) (A : List Nat) : Mem := fun k => p.key A k
def keyRead (p : Base) (m : Mem) : Keys := fun k => if k < p.d then (m k).toNat else 0

theorem key_read {p : Base} {A : List Nat} {m : Mem} (hm : Agrees p.d m (p.keyMem A)) :
    p.keyRead m = p.key A := by
  funext k
  dsimp only [keyRead]
  split
  · rename_i h; rw [hm k h]; rfl
  · rename_i h
    rw [key,List.getElem?_eq_none (Nat.le_trans (p.keys_len A) (by omega))]
    rfl

structure Pairing (p : Base) (g : Subset.Grid) : Prop where
  frame : g.p.b = p.b
  pad : g.s.pad = p.d
  enough : g.u*p.B + g.s.b*g.s.a ≤ g.s.A*g.s.a

theorem Pairing.cut {p : Base} {g : Subset.Grid} (h : p.Pairing g) : g.s.U ≤ p.d :=
  Nat.le_trans g.s.room (Nat.le_of_eq h.pad)

theorem Pairing.ready {p : Base} {g : Subset.Grid} {A : List Nat} (h : p.Pairing g)
    (hn : A.length < p.b.Q*p.B) : g.Ready (p.matrix A) := by
  have ho := rows hn
  refine ⟨by rw [h.frame]; exact p.wide,ho.mono,?_,by rw [h.pad]; exact ho.pad,?_⟩
  · intro k i; rw [h.frame]
    exact Nat.lt_of_le_of_lt (p.bounded A k i) (Nat.lt_of_lt_of_le hn p.maxN)
  · intro b
    have hv := votes h.cut A (Nat.mul_le_mul_right g.u (Nat.le_succ b))
    rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hv
    unfold Subset.Shape.Fits Subset.Grid.active
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_right hv _) h.enough

end Base

end RangeMode.Ladder
