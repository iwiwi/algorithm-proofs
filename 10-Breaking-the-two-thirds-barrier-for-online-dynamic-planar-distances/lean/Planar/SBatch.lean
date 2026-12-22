module
public import Planar.SScan

@[expose] public section

namespace Planar.SCPU
open Cell QFast
variable {V : Type} {b : Book V} {x : Hub} {W H a : Nat} {k : Key} {ks : List Key}

def key (k : Key) := pair (nat k.1) (nat k.2)
theorem key_bound (q : b.has k) : k.2 ≤ b.volume :=
  Nat.le_trans (Nat.le_of_lt q.2)
    (QCircuit.dominates (fun j => (b.get j).size) (List.mem_range.mpr q.1))

namespace Bank
structure Jobs (b : Book V) (W : Nat) (ks : List Key) (x : Hub) : Prop where
  ready : Good b x W
  available : ∀ k ∈ ks, b.has k ∧ Book.seen x k = none
  distinct : ks.Nodup

theorem Jobs.one (p : Jobs b W (k::ks) x) : b.has k ∧ Book.seen x k = none :=
  p.available _ List.mem_cons_self

theorem Jobs.step (p : Jobs b W (k::ks) x) (q : b.valid H) (u : a ≤ W) :
    Jobs b W ks (b.step x k a) := by
  obtain ⟨ne,v⟩ := List.nodup_cons.mp p.distinct
  refine ⟨p.ready.step q p.one.1 p.one.2 u,?_,v⟩
  intro j m
  rw [Book.step_seen,ite_eq_right (by intro h;subst j;contradiction)]
  exact p.available _ (List.mem_cons_of_mem _ m)

theorem Jobs.finish (p : Jobs b W ks x) (q : b.valid H) (u : a ≤ W) :
    Good b (b.batch a ks x) W := by
  induction ks generalizing x with
  | nil => exact p.ready
  | cons _ _ ih => exact ih (p.step q u)

theorem batch (b : Book V) (x : Hub) (a : Nat) (ks : List Key) :
    ks.foldl (fun y j => b.step y j a) x = b.batch a ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

end Bank

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type} {e : (i : I) → A i → Nat}
   {b : (i : I) → Book (A i)} {x : I → Hub} {W a : I → Nat} {ks : I → List Key}

theorem Central.batch (u : G.Central e b x W) (v : G.Idx a) (p : ∀ i, a i ≤ W i)
    (l : G.Fast (fun i => seq key (ks i))) (start : ∀ i, Bank.Jobs (b i) (W i) (ks i) (x i)) :
    G.Paid (fun i => Bank.full (b i) ((b i).batch (a i) (ks i) (x i))) (fun i => (ks i).length) := by
  let w := fun (_ : I) (_ : Key) => 0
  let step := fun (i : I) (y : Hub) (j : Key) => (b i).step y j (a i)
  let R := fun i => Bank.Jobs (b i) (W i)
  have run : Scan.Stable R step := fun i _ _ _ r =>
    r.step (u.info.valid i).choose_spec (p i)
  have bill : G.Paid (fun i => Bank.full (b i) ((ks i).foldl (step i) (x i)))
      (fun i => (ks i).length+Credit.total (w i) (ks i)) := by
    apply scan (A:=fun _ => Key) (X:=fun _ => Hub) (code:=fun _ => key)
      (store:=fun i => Bank.full (b i)) l u.rep start run w
    intro J H f y ys st q arg tab valid
    have c := u.info.pull q
    have z : H.Central (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => b (f j))
        st (fun j => W (f j)) :=
      ⟨c,u.scale.pull q,tab,fun j => (valid j).ready⟩
    have j₁ : H.Idx (fun j => (y j).1) :=
      ⟨arg.left,c.count.2.mono (fun j => Nat.le_of_lt (valid j).one.1.1)⟩
    have j₂ : H.Idx (fun j => (y j).2) :=
      ⟨arg.right,c.volume.mono (fun j => key_bound (valid j).one.1)⟩
    exact (z.step (k:=y) j₁ j₂ (v.pull q) (fun j => (valid j).one.1)
      (fun j => (valid j).one.2) (fun j => p _)).rep
  refine Paid.same (bill.le ?_) ?_
  · intro i;rw [QCircuit.total_zero _ (w i) (fun _ _ => rfl),Nat.add_zero];exact Nat.le_refl _
  · intro i;exact congrArg _ (Bank.batch ..)

end Ctx
end Planar.SCPU
