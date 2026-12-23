module

public import Diameter.Advance

@[expose] public section

/-!
# The linear join

Each recursive call consumes at least one node in the two stacks,
including calls that discard a root and expose its children.
-/

namespace Diameter.Polygon

def join (q : Test) : Nat → Nat → Nat → Stack → Stack → Meter Tree
  | 0, _, _, _, _ => ⟨.leaf,1⟩
  | n+1, a, b, x, y =>
    let l := probeGreen q a b x
    let r := probeRed q a b y
    let z := match l.out, r.out with
      | some s, _ => join q n a b s y
      | _, some s => join q n a b x s
      | none, none =>
        let f := advance q a b x y
        let next := match f.out with
          | .finish => Meter.unit Tree.leaf
          | .fromGreen c t s =>
            let u := join q n c b s y
            ⟨.fork c t u.out,u.work⟩
          | .fromRed d t s =>
            let u := join q n a d x s
            ⟨.fork d u.out t,u.work⟩
        next.add f.work
    z.add (l.work+r.work+1)

variable {p g h : Edges} {l m r fee a b n : Nat} {q : Test} {x y : Stack}

theorem join_spec (M : Merge p g h l m r q fee) (lo : l ≤ a) (hi : b ≤ r)
    (k : Green p g m a x) (j : Red p h m b y) (ab : p a b)
    (fuel : weight x + weight y < n) :
    Fits p a b (join q n a b x y).out ∧
    (join q n a b x y).work ≤ n * (3*fee+5) := by
  induction n generalizing a b x y with
  | zero => omega
  | succ n ih =>
    obtain ⟨cost₁,f₁⟩ := probeGreen_spec k M lo j.gt hi
    obtain ⟨cost₂,f₂⟩ := probeRed_spec j M lo k.le hi
    simp only [join,Meter.add_out,Meter.add_work,Nat.succ_mul n]
    cases e₁ : (probeGreen q a b x).out with
    | some s =>
      rw [e₁] at f₁
      obtain ⟨valid,less⟩ := f₁
      obtain ⟨ok,bound⟩ := ih lo hi valid j ab (by omega)
      exact ⟨ok,by simp only; omega⟩
    | none =>
      rw [e₁] at f₁
      cases e₂ : (probeRed q a b y).out with
      | some s =>
        rw [e₂] at f₂
        obtain ⟨valid,less⟩ := f₂
        obtain ⟨ok,bound⟩ := ih lo hi k valid ab (by omega)
        exact ⟨ok,by simp only; omega⟩
      | none =>
        rw [e₂] at f₂
        obtain ⟨cost₃,step⟩ := advance_spec M lo hi k j ab f₁ f₂
        simp only [Meter.add_out,Meter.add_work]
        cases eq : (advance q a b x y).out with
        | finish =>
          rw [eq] at step
          have : 0 ≤ n * (3*fee+5) := Nat.zero_le _
          exact ⟨.leaf ab step,by simp only [Meter.unit]; omega⟩
        | fromGreen c t s =>
          rw [eq] at step
          obtain ⟨f,cb,rest,less⟩ := step
          have := f.lt
          obtain ⟨ok,bound⟩ := ih (by omega) hi rest j cb (by omega)
          exact ⟨.fork ab f ok,by simp only; omega⟩
        | fromRed d t s =>
          rw [eq] at step
          obtain ⟨f,ad,rest,less⟩ := step
          have := f.lt
          obtain ⟨ok,bound⟩ := ih lo (by omega) k rest ad (by omega)
          exact ⟨.fork ab ok f,by simp only; omega⟩

end Diameter.Polygon
