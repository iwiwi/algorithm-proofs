module

public import RangeMode.AgSalt

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Sweep Thin

theorem screen_header_time (a : Band.Params) :
    a.screen.directory*(a.d*a.Z^5) ≤ surveyWork a := by
  change a.G*(a.G*(4*3))*(a.d*a.Z^5)≤_
  have hh : 12*a.Z^5≤a.Z^6 := by
    rw [Nat.pow_succ' (n:=5)]; exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 12≤16) a.wide)
  apply Nat.le_trans _ (survey_graph a (by decide : 6≤62))
  apply Nat.le_trans _ (Nat.mul_le_mul_left (graphTime a) hh)
  unfold graphTime pairCount; rw [show 4*3=12 by decide]; exact Nat.le_of_eq (by ac_rfl)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y k c : I → Nat}

theorem Centered.cutBound (p : Centered e a A) (i : I) (x y k : Nat) :
    (a i).core.cut ((a i).common.P (A i)) x y k≤(a i).N :=
  Nat.le_trans (Nat.sub_le ..) (center_bound _ (link_small (p.link i)) _ _)

theorem Centered.constants (p : Centered e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hk : Know e k) (s : I → Nat) :
    Writes e (fun i => (a i).screen.width)
      (fun i => (a i).screen.constants ((a i).common.P (A i)) (x i) (y i) (k i))
      (fun i => (a i).d*(a i).Z^5) s := by
  have hc := p.cut hx hi hy hj hk
  have ht := (p.modChoice hx hi hy hj hc (fun _ => p.cutBound _ _ _ _)).mono
    (s:=fun i => (a i).d*(a i).Z^5) (fun i => Nat.mul_le_mul_left _ ((a i).power (by decide)))
  have hz := p.saltChoice hx hi hy hj hc (fun _ => p.cutBound _ _ _ _)
  have ha := Writes.single p.room ht (s:=s)
  have hb := Writes.single p.room ((hc.eval _).mod ht) (s:=s)
  apply ((ha.join hb).join (Writes.single p.room hz)).congr
  intro i j hj
  change j<3 at hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> rfl

theorem Centered.listings (p : Centered e a A) (s : I → Nat) :
    Writes e (fun i => (a i).screen.directory)
      (fun i => (a i).screen.listings ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) s := by
  apply Writes.mono (t:=fun i => (a i).screen.directory*((a i).d*(a i).Z^5)) _
    (fun _ => screen_header_time _)
  have ht (i : I) := Nat.mul_pos (a i).dp (Nat.pow_pos (n:=5) (a i).zp)
  unfold Screen.listings Screen.directory
  apply Prints.grid (t:=fun i => (a i).d*(a i).Z^5) p.G
    (fun i => Nat.mul_pos (a i).gp (by decide : 0<4*3)) ht
  intro J g f x hf hx hi
  apply Prints.grid (m:=fun i => 4*(a (f i)).screen.width) (p.G.pull hf)
    (fun _ => (by decide : 0<4*3)) (fun _ => ht _)
  intro L h u y hu hy hj
  apply Prints.grid (m:=fun i => (a (f (u i))).screen.width)
    ((p.lit 4 (by decide)).pull (hf.trans hu)) (fun _ => (by decide : 0<3)) (fun _ => ht _)
  intro K r w k hw hk _
  exact Prints.make ((p.pull (hf.trans (hu.trans hw))).constants
    (hx.pull (hu.trans hw)) (fun _ => hi _) (hy.pull hw) (fun _ => hj _) hk _)
    (fun _ => (by decide : 0<3))

end RangeMode.AG
