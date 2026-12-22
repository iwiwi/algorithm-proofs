module

public import RangeMode.AgJumpBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Sweep Ladder

def indexSize (a : Band.Params) (n : Nat) := a.common.p.d+a.board.jumps n

def indexData (a : Band.Params) (A : List Nat) :=
  Thin.append a.common.p.d (a.common.p.keyMem A) (prefixBlock a A)

theorem full_index {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) :
    indexSize a A.length≤16*a.W := by
  have hn := Nat.le_trans (Nat.le_of_lt (link_small h)) a.NW
  have ht := Nat.le_trans (Ztab a) a.NW
  have hp := a.pages_le; have hw := Wp a
  have hd := Nat.le_trans a.dq a.QW
  change a.common.p.d+Four.words A.length a.pages a.t≤_
  rw [a.eq_d]
  unfold Four.words Jump.size; omega

theorem near_big (a : Band.Params) : 8192*a.W≤near a 10 := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 8192≤16^10)
    (Nat.pow_le_pow_left a.wide _))

theorem cells_budget {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) :
    Fine.cells a.board A≤near a 10 := by
  have := Fine.extent h
  rw [←band_size] at this
  have := Nat.le_trans (Nat.le_of_lt (link_small h)) a.NW
  apply Nat.le_trans _ (near_big a)
  omega

theorem count_budget {a : Band.Params} {A : List Nat} (h : Fine.Linked Bulk.standard A.length a) :
    A.length≤near a 10 :=
  Nat.le_trans (Nat.le_of_lt (link_small h)) (Nat.le_trans a.NW (W_near _ _))

theorem d_budget (a : Band.Params) : a.common.p.d≤near a 10 := by
  rw [a.eq_d]; exact Nat.le_trans a.dq (Nat.le_trans a.QW (W_near _ _))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params} {x y : I → Nat}

theorem Palette.jumps (p : Palette e a A) :
    Writes e (fun i => (a i).board.jumps (A i).length)
      (fun i => prefixBlock (a i) (A i)) (fun i => near (a i) 10)
      (fun i => 6*(a i).W) := by
  have hw (i) := Nat.le_trans (a i).dq (a i).QW
  have hh (i) := Wp (a i)
  apply ((p.writeSums (fun _ => 0)).mono (u:=fun i => near (a i) 10)
    (fun _ => near_mono _ (by decide))).usingTable (b:=fun _ => 0)
  · intro i; have := hw i; have := hh i; omega
  · intro i; have := hw i; have := hh i; omega
  · intro i; apply Nat.le_trans _ (near_big _); have := hw i; have := hh i; omega
  · intro i
    exact Nat.le_trans (Nat.le_add_left _ ((a i).common.p.d))
      (Nat.le_trans (full_index (p.link i)) (Nat.le_trans (Nat.mul_le_mul_right _
        (by decide : 16≤8192)) (near_big _)))
  intro J g f hf hc
  exact (Cumulative.mk (p.pull hf) hc).jump (fun _ => 0)

theorem Dataset.index (p : Dataset e a A) :
    Writes e (fun i => indexSize (a i) (A i).length)
      (fun i => indexData (a i) (A i)) (fun i => near (a i) 10)
      (fun i => 12*(a i).W) := by
  have hn (i) := Nat.le_trans (Nat.le_of_lt (link_small (p.link i))) (a i).NW
  have hl (i) := leaders_length (A i)
  have hh (i) := Wp (a i)
  have hs := Writes.mono (p.leaders) (u:=fun i => near (a i) 10) (fun i =>
    Nat.mul_le_mul (hn i) (Nat.le_trans (LZ _) (Nat.le_trans
      (Nat.le_of_eq (Nat.pow_one _).symm) ((a i).power (by decide)))))
  apply hs.usingTable (b:=fun i => 6*(a i).W)
  · intro i; have := hl i; have := hn i; have := hh i; dsimp only [leadSpace]; omega
  · intro i; have := hl i; have := hn i; have := hh i; dsimp only; omega
  · exact fun i => Nat.le_trans (hl i) (count_budget (p.link i))
  · exact fun i => Nat.le_trans (full_index (p.link i)) (Nat.le_trans
      (Nat.mul_le_mul_right _ (by decide : 16≤8192)) (near_big _))
  intro J g f hf hc
  have hp : Palette g (fun i => a (f i)) (fun i => A (f i)) := ⟨p.pull hf,hc.list⟩
  exact ((hp.writeKeys _).mono (fun _ => d_budget _)).join hp.jumps

end RangeMode.AG
