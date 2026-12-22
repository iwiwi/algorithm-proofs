module

public import RangeMode.AgMeetSeeds

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Digits Deep

def paneCode (a : Band.Params) (A : List Nat) (side : Bool) (x y j : Nat) :=
  let P := a.common.P A
  let c := a.core.cut P x y j
  let m := a.screen.modulus P x y c
  a.screen.code (if side then y else x) m (c%m) (a.screen.salt P 0 x y c)

theorem pane_digits (a : Band.Params) (A : List Nat) (x y j : Nat) :
    let P := a.common.P A
    let c := a.core.cut P x y j
    let m := a.screen.modulus P x y c
    m<a.screen.rad ∧ c%m<a.screen.rad ∧ a.screen.salt P 0 x y c<a.screen.seeds := by
  let P := a.common.P A
  let c := a.core.cut P x y j
  have hm : 0<a.screen.modulus P x y c ∧ a.screen.modulus P x y c<a.screen.rad :=
    mod_range a.screen.ηp _ _ _ _
  exact ⟨hm.2,Nat.lt_trans (Nat.mod_lt _ hm.1) hm.2,seed_bound ..⟩

theorem paneCode_lt {a : Band.Params} (A : List Nat) (side : Bool) {x y : Nat} (j : Nat)
    (hx : x<a.G) (hy : y<a.G) : paneCode a A side x y j<a.screen.contexts := by
  have hu := pane_digits a A x y j
  have hv : (if side then y else x)<a.G := by split <;> assumption
  exact pair_lt (pair_lt (pair_lt hv hu.1) hu.2.1) hu.2.2

theorem paneCode_eq {a : Band.Params} (z : Geometry a) (A : List Nat) (side : Bool) (x y j k : Nat) :
    a.screen.pane (a.common.P A) 0 side (paneCode a A side x y j) k=
      (if side then z.grid.Y (a.common.P A) x y j else z.grid.X (a.common.P A) x y j) k := by
  have hu := pane_digits a A x y j
  simp only [paneCode,Sweep.Screen.pane,Sweep.Screen.code,pair_fst hu.2.2,pair_snd hu.2.2,
    pair_fst hu.2.1,pair_snd hu.2.1,pair_fst hu.1,pair_snd hu.1]
  cases side <;> rfl

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat} {x y j : I → Nat}

theorem Centered.paneCode (h : Centered e a A) (side : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hj : Know e j) :
    Eval e (fun i => AG.paneCode (a i) (A i) side (x i) (y i) (j i))
      (fun i => edgeWork (a i) 5) := by
  have hc := h.cut hx hi hy hl hj
  have hm := (h.modChoice hx hi hy hl hc (fun _ => h.cutBound ..)).mono
    (s:=fun i => edgeWork (a i) 5) (fun _ => edge_mono _ (by decide))
  have ht := h.saltChoice hx hi hy hl hc (fun _ => h.cutBound ..)
  apply hm.afterPair ht
  intro g hf hu hv
  have hq := h.pull hf
  have hw : Know g (fun i => if side then y i else x i) := by
    cases side
    · exact hx.pull hf
    exact hy.pull hf
  have hl₁ := hw.addr.pair hu.addr hq.rad.addr hq.room
  have hl₂ := hl₁.pair ((hc.pull hf).mod hu).addr hq.rad.addr hq.room
  exact (hl₂.pair hv.addr hq.seeds.addr hq.room).know
    (hq.nat (fun i => Nat.le_trans (Nat.le_of_lt (paneCode_lt (A i) side (j i)
      (hi i) (hl i))) (context_fit _))) |>.eval _

end RangeMode.AG
