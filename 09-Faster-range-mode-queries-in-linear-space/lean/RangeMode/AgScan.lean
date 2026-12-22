module

public import RangeMode.AgJoin

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Acc Pass)
open Thin Probe

abbrev Rule := Nat → Nat → Acc

def roll (a : Acc) (r : Rule) : Nat → Acc
  | 0 => a
  | j+1 =>
    let b := roll a r j
    b.join (r j b.last)

theorem roll_step (a : Acc) (r : Rule) (j : Nat) :
    roll a r (j+1)=(roll a r j).join (r j (roll a r j).last) := rfl

theorem roll_succ (a : Acc) (r : Rule) (j : Nat) :
    roll a r (j+1)=roll (a.join (r 0 a.last)) (fun i => r (i+1)) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [roll_step,ih,roll_step _ (fun i => r (i+1))]

theorem roll_cost (a : Acc) (r : Rule) (n : Nat) :
    total n (fun j => (r j (roll a r j).last).finish.length)+a.full.length =
      n+(roll a r n).full.length := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [total,finish_len,roll_step _ _ j]
    simp only [Acc.join,List.length_append]
    omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n t : I → Nat} {a : I → Acc} {r : I → Rule}

structure Rules (e : Env I) (n : I → Nat) (r : I → Rule) : Prop where
  apply : ∀ {J : Type} {g : Env J} {f : J → I} {j x : J → Nat},
    Refines e g f → Know g j → (∀ i, j i<n (f i)) → Know g x →
    Carry g (fun i => r (f i) (j i) (x i))

theorem Rules.use (h : Rules e n r) (hn : Know e n) (a : I → Acc) :
    Extend e a (fun i => roll (a i) (r i) (n i))
      (fun i => 2*n i + (roll (a i) (r i) (n i)).full.length - (a i).full.length) := by
  let b := fun i => roll (a i) (r i)
  let τ := fun i j => (r i j (b i j).last).finish.length
  have hg : Extend e (fun i => b i 0) (fun i => b i (n i))
      (fun i => n i+total (n i) (τ i)) := by
    apply Extend.times (a:=b) hn
    intro J g f j hf hj hi
    exact Extend.join (b:=fun i => r (f i) (j i) (b (f i) (j i)).last)
      (fun hk => h.apply (hf.trans hk) (hj.pull hk) (fun _ => hi _))
  apply hg.mono
  intro i
  have hh := roll_cost (a i) (r i) (n i)
  unfold τ b; omega

def linkRule (p : Pass) (m l r : Mem) (s g : Nat) (v : List Nat) : Rule :=
  fun j last =>
    let c := nth v j
    p.lookup m s last c (p.read l g c) (p.read r g c)

theorem roll_scan (p : Pass) (m l r : Mem) (s g : Nat) (v : List Nat) (a : Acc) :
    roll a (linkRule p m l r s g v) v.length = (p.scan m l r s g v a).val := by
  induction v generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,roll_succ]
    exact ih (p.add m l r s g x a)

def clipRule (p : Clip.Panel) (m v : Mem) (i j : Nat) : Rule :=
  fun k last => p.lookup m i last (p.fetch v (j+k))

theorem roll_clip (p : Clip.Panel) (m v : Mem) (i j k : Nat) (a : Acc) :
    roll a (clipRule p m v i j) k = (p.loop m v i j k a).val := by
  induction k generalizing a j with
  | zero => rfl
  | succ k ih =>
    rw [roll_succ]
    have he : (fun b => clipRule p m v i j (b+1))=clipRule p m v i (j+1) := by
      funext b z
      simp only [clipRule,show j+(b+1)=j+1+b by omega]
    rw [he,ih]; rfl

end RangeMode.AG
