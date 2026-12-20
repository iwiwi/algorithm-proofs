module

public import Interval.FixTicks

@[expose] public section

namespace Interval.Direct.Meter

open OrderedKeys (Tree)
variable {τ : Domain}

def build (w : Params) (z : Fence τ) :
    Tree τ → Pool τ.T → IndexTree τ → Costed (Built τ)
  | _, [], s => ⟨⟨reuse s,1⟩,1⟩
  | .empty, i :: _, _ => ⟨⟨.single (single (bound z) i) i,1⟩,1⟩
  | .node _ x l r, i :: is, s =>
    let xs := i :: is
    let a := build w z l (lower x xs) s.left
    let b := build w (some x) r (upper x xs) s.right
    let u := a.value.patch.top
    let v := b.value.patch.top
    let z' := fix w (bound z) (joinTest s.top u v) (Tick.joinTest u v)
    ⟨⟨.fork z'.value.table a.value.patch b.value.patch,
       1+xs.length+z'.value.blocks w+a.value.work+b.value.work⟩,
     1+3*xs.length+z'.ticks+a.ticks+b.ticks⟩

variable {X : Times τ} {w : Params} {z : Fence τ} {t : Tree τ}
  {p xs : Pool τ.T} {s : IndexTree τ} {f : Fresh}

theorem build_ok (world : World w X) (reg : Region X z t p)
    (idx : Index X z t (older X f p) s)
    (perm : xs.Perm (localJobs X f p)) :
    let b := Direct.build w z t xs s
    Accounts w b b.work (build w z t xs s) := by
  have unit := tariff_pos w
  induction t generalizing z p xs s with
  | empty =>
    cases xs <;> exact ⟨rfl,by change 1 ≤ tariff w * 1; rw [Nat.mul_one]; exact unit⟩
  | node m x l r il ir =>
    cases xs with
    | nil => exact ⟨rfl,by change 1 ≤ tariff w * 1; rw [Nat.mul_one]; exact unit⟩
    | cons i is =>
      let xs := i :: is
      have lo : (lower x xs).Perm (localJobs X f (lower x p)) := by
        rw [← jobs_lower]; exact perm.filter _
      have hi : (upper x xs).Perm (localJobs X f (upper x p)) := by
        rw [← jobs_upper]; exact perm.filter _
      have left := idx.left
      have right := idx.right
      rw [older_lower] at left
      rw [older_upper] at right
      obtain ⟨el,cl⟩ := il reg.left left lo
      obtain ⟨er,cr⟩ := ir reg.right right hi
      obtain ⟨_,dl,_⟩ := Direct.build_ok world reg.left left lo (Nat.le_refl _)
      obtain ⟨_,dr,_⟩ := Direct.build_ok world reg.right right hi (Nat.le_refl _)
      have sl := Tick.bounded world reg.axis.point dl.here.data
      have sr := Tick.bounded world reg.axis.right.point dr.here.data
      let u := (Direct.build w z l (lower x xs) s.left).patch.top
      let v := (Direct.build w (some x) r (upper x xs) s.right).patch.top
      obtain ⟨ef,cf⟩ := fix_ok (joinTest s.top u v) (bound z) (price := Tick.joinTest u v)
        (fun a b => Nat.le_trans (Tick.join_le sl sr a b) (Nat.mul_le_mul_right _ (by decide)))
      have cap := Nat.mul_le_mul_right xs.length (show 3 ≤ tariff w by unfold tariff line; omega)
      dsimp only [u,v,xs] at el cl er cr ef cf cap
      dsimp only
      rw [build,Direct.build]
      simp only [Accounts,el,er,ef,true_and,Nat.mul_add,Nat.mul_one]
      omega

end Interval.Direct.Meter
