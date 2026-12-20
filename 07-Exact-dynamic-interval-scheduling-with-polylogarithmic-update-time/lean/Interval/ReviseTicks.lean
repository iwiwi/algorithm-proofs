module

public import Interval.BuildTicks

@[expose] public section

namespace Interval.Direct.Meter
open OrderedKeys (Tree Token)
variable {τ : Domain}

def recombine (w : Params) (z : Fence τ) (old : Book τ) (base : IndexTree τ)
    (l r : Book τ) (y : Point τ) (cost ticks : Nat) : Costed (Changed τ) :=
  let test := updateTest old.top y (joinTest base.top l.top r.top)
  let price := Tick.updateTest old.top y (Tick.joinTest l.top r.top)
  let v := fix w (bound z) test price
  ⟨⟨.fork v.value.table l r,y,1+v.value.blocks w+cost⟩,ticks+v.ticks⟩

def revise (w : Params) (z : Fence τ) (i : Job τ.T) :
    Tree τ → Book τ → IndexTree τ → Costed (Changed τ)
  | .empty, _, _ => ⟨⟨reuse .empty,.center i.r,1⟩,1⟩
  | .node _ x l r, u, s =>
    if leftOf x i then
      let a := revise w z i l u.left s.left
      let y := (u.right.top.full.read a.value.terminal).last
      recombine w z u s a.value.patch u.right y a.value.work
        (1+Tick.get a.value.terminal u.right.top.full+a.ticks)
    else
      let b := revise w (some x) i r u.right s.right
      recombine w z u s u.left b.value.patch b.value.terminal b.value.work (1+b.ticks)

variable {X : Times τ} {w : Params} {z : Fence τ} {t : Tree τ}
  {c : Nat} {p q : Pool τ.T} {f : Fresh} {G : List Nat} {i : Job τ.T}
  {s : IndexTree τ} {u : Book τ}

theorem recombine_ok {l r : Book τ} {cost ticks : Nat}
    (prior : Tick.Bounded w u.top.full)
    (le : Tick.Bounded w l.top.full ∧ Tick.Bounded w l.top.mask)
    (re : Tick.Bounded w r.top.full ∧ Tick.Bounded w r.top.mask)
    (cheap : ticks ≤ tariff w + tariff w * cost) (z : Fence τ) (s : IndexTree τ) (y : Point τ) :
    let b := Direct.recombine w z u s l r y cost
    Accounts w b b.work (recombine w z u s l r y cost ticks) := by
  obtain ⟨eq,pay⟩ := fix_ok (updateTest u.top y (joinTest s.top l.top r.top))
    (bound z) (price := Tick.updateTest u.top y (Tick.joinTest l.top r.top))
    (Tick.update_le prior le re y)
  simp only [Accounts,recombine,Direct.recombine,eq,true_and,Nat.mul_add,Nat.mul_one]
  omega

theorem revise_ok (world : World w X) (zone : Region X z t p) (e : Excise p i q)
    (old : Layer X z t p f u G c) (idx : Index X z t (older X f q) s) :
    let b := Direct.revise w z i t u s
    Accounts w b b.work (revise w z i t u s) := by
  induction t generalizing z p q G u c s with
  | empty =>
    exact ⟨rfl,by change 1 ≤ tariff w * 1; rw [Nat.mul_one]; exact tariff_pos _⟩
  | node m x l r il ir =>
    have a := idx.left
    have b := idx.right
    rw [older_lower] at a
    rw [older_upper] at b
    obtain ⟨prev,L,R,cl,cr,le,re,_,_⟩ := old
    have prior := Tick.bounded world zone.axis.point prev.data
    dsimp only
    rw [revise,Direct.revise]
    split
    next test =>
      obtain ⟨cut,_⟩ := excise_left e test
      obtain ⟨eq,pay⟩ := il zone.left cut le a
      obtain ⟨_,valid,_⟩ := Direct.revise_ok world zone.left cut le a (Nat.le_refl _)
      have vl := Tick.bounded world zone.axis.point valid.here.data
      have vr := Tick.bounded world zone.axis.right.point re.here.data
      simp only [eq]
      apply recombine_ok prior.1 vl vr
      have cost := vr.1.point (Direct.revise w z i l u.left s.left).terminal
      have unit : 1+12*line w ≤ tariff w := by unfold tariff line; omega
      omega
    next test =>
      obtain ⟨_,cut⟩ := excise_right e test
      obtain ⟨eq,pay⟩ := ir zone.right cut re b
      obtain ⟨_,valid,_⟩ := Direct.revise_ok world zone.right cut re b (Nat.le_refl _)
      have vl := Tick.bounded world zone.axis.point le.here.data
      have vr := Tick.bounded world zone.axis.right.point valid.here.data
      simp only [eq]
      apply recombine_ok prior.1 vl vr
      have := tariff_pos w
      omega

end Interval.Direct.Meter
