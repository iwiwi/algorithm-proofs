module

public import RangeMode.SweepQuantile

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

structure Zone where
  a : Ref.Core
  B : Nat
  s : Nat
  cap : Nat
  hp : 0 < s
  bp : 0 < B
  span : s^2 * B ≤ a.b.p.D
  flip : Bool := false
  limit : Nat := B

namespace Zone

def G (z : Zone) := z.a.b.p.G
def d (z : Zone) := z.s^2 * z.B
theorem gp (z : Zone) : 0 < z.G := z.a.gp
theorem dp (z : Zone) : 0 < z.d := Nat.mul_pos (Nat.pow_pos z.hp) z.bp
theorem within (z : Zone) : z.d ≤ z.a.b.p.D := z.span

def left (z : Zone) (g h : Nat) := if z.flip then h else g
def right (z : Zone) (g h : Nat) := if z.flip then g else h
def pivot (z : Zone) (P : Prefixes) (g h : Nat) := z.a.b.center P (z.left g h) (z.right g h)

def y (z : Zone) (P : Prefixes) (h k : Nat) : Int :=
  if z.flip then
    if z.a.b.active P h k && z.a.free P h k then -(z.a.b.quotient P h k : Int)
    else -((2:Nat)^z.a.b.p.l : Nat) - (8:Int)
  else if z.a.b.active P h k then (z.a.b.quotient P h k : Int) + 4 else 0

def v (z : Zone) (P : Prefixes) (g h k : Nat) : Int :=
  z.y P h k - z.pivot P g h

def ok (z : Zone) (P : Prefixes) (g h : Nat) :=
  decide (z.left g h ≤ z.right g h) && !z.a.bad P z.limit (z.left g h) (z.right g h)

def initial (z : Zone) (P : Prefixes) : Pool := ⟨z.G,z.d,z.cap,z.gp,z.ok P,z.v P⟩
def row (z : Zone) (P : Prefixes) (l : Nat) := (z.initial P).phases z.s l

theorem same (z : Zone) (P : Prefixes) (l : Nat) :
    (z.row P l).G = z.G ∧ (z.row P l).d = z.d ∧
    (z.row P l).P = z.cap ∧ (z.row P l).v = z.v P := Pool.same _ _ _

theorem ok_col {z : Zone} {P : Prefixes} {l g i : Nat}
    (h : (z.row P l).picked g i < z.cap) :
    z.ok P g ((z.row P l).ref i ((z.row P l).picked g i)) := by
  apply Pool.fewer (i := l) (s := z.s) (p := z.initial P)
  apply Pool.chosen
  exact Nat.lt_of_lt_of_eq h (z.same P l).2.2.1.symm

theorem strict {z : Zone} {P : Prefixes} {g h b k : Nat}
    (hn : z.flip = false) (hp : z.a.b.Monotone P) (hk : k < z.d) (ha : z.a.b.active P g k)
    (hb : z.a.b.active P h k) (hg : g ≤ b)
    (he : (z.a.graph P).edge g h k) (hf : (z.a.graph P).edge g b k = false) :
    z.v P g b k < z.v P g h k := by
  have hd := Nat.lt_of_lt_of_le hk z.within
  obtain ⟨r,hr,ht⟩ := (z.a.edge_iff ..).mp he
  rw [Ref.Core.cut] at ht
  simp only [v,y,pivot,left,right,hn,Bool.false_eq_true,ite_false,hb,ite_true]
  split
  · rename_i hx
    have hm : z.a.b.quotient P g k ≤ z.a.b.quotient P b k :=
      Nat.div_le_div_right (hp.mono k hd _ _ (Nat.mul_le_mul_right _ hg))
    have hc : z.a.b.coarse P g b k ≤ z.a.b.center P g b :=
      (Directory.champion_spec z.a.dp _).2 k hd
    rw [Frame.coarse,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨ha,hx⟩)] at hc
    apply Int.lt_of_not_ge; intro hw
    apply Bool.eq_false_iff.mp hf
    apply (z.a.edge_iff ..).mpr
    refine ⟨z.a.b.center P g b - (z.a.b.quotient P b k-z.a.b.quotient P g k),by omega,?_⟩
    rw [Ref.Core.cut]; omega
  · omega

def selectedRef (z : Zone) (P : Prefixes) (l g i : Nat) :=
  (z.row P l).ref i ((z.row P l).picked g i)

def touched (z : Zone) (P : Prefixes) (l g i k : Nat) :=
  let b := z.selectedRef P l g i
  decide ((z.row P l).picked g i < z.cap) &&
    (z.a.free P (z.left g b) k && (z.a.graph P).edge (z.left g b) (z.right g b) k)

def patch (z : Zone) (P : Prefixes) (l g k : Nat) :=
  (List.range z.s).any fun i => z.touched P l g i k

theorem patch_small (z : Zone) (P : Prefixes) (l g : Nat) :
    weight z.a.b.p.D (z.patch P l g) ≤ z.s*z.limit := by
  have he : weight z.a.b.p.D (fun _ => false) = 0 := by simp [weight,bit,total_const]
  rw [← Nat.zero_add (z.s*z.limit),← he]
  apply union_le (z.touched P l g)
  · intro k _ hk
    right
    simpa [patch] using hk
  · intro i _
    by_cases h : (z.row P l).picked g i < z.cap
    · have hh := (Bool.and_eq_true_iff.mp (ok_col h)).2
      let b := z.selectedRef P l g i
      have hb : z.a.bad P z.limit (z.left g b) (z.right g b) = false := by simpa using! hh
      apply Nat.le_trans _ (Ref.Core.thin hb)
      apply count_le; intro k _ hk
      exact (Bool.and_eq_true_iff.mp hk).2
    · simp [touched,h,weight,bit,total_const]

end Zone

end RangeMode.Sweep
