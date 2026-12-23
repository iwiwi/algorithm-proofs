module

public import Diameter.Families

@[expose] public section

/-!
# Materializing a refinement at one target size
-/

namespace Diameter

def sumOf {T : Type u} (g : T → Nat) (xs : List T) := (xs.map g).sum

@[simp] theorem sumOf_nil {T : Type u} (g : T → Nat) : sumOf g [] = 0 := rfl

@[simp] theorem sumOf_cons {T : Type u} (g : T → Nat) (x : T) (xs : List T) :
    sumOf g (x :: xs) = g x + sumOf g xs := by simp [sumOf]

@[simp] theorem sumOf_append {T : Type u} (g : T → Nat) (xs ys : List T) :
    sumOf g (xs ++ ys) = sumOf g xs + sumOf g ys := by simp [sumOf]

namespace Carve

open Growth

variable {X Y : Type} {G : Planar.QCircuit.Layout X Y} {u v w : Patch G}
  {k r L d f : Nat} {xs ys : List (Patch G)}

def refineAt (r L k : Nat) : Nat → Patch G → Meter (List (Patch G))
  | 0, u => ⟨[u],1⟩
  | f+1, u =>
    let t := step r L k u
    match t.out with
    | none => ⟨[u],t.work+3⟩
    | some (v,w) =>
      let l := refineAt r L k f v
      let b := refineAt r L k f w
      ⟨l.out++b.out,t.work+l.work+b.work+2*l.out.length+5⟩

structure Divided (r L d f : Nat) (u : Patch G) (xs : List (Patch G)) : Prop where
  members : Family u xs
  target : ∀ v ∈ xs, Ready r L v ∧ v.p.h ≤ u.p.h ∧ v.p.holes ≤ u.p.holes+f
  spent : sumOf (credit r L (d+f)) xs ≤ credit r L d u
  count : r*xs.length ≤ r+f*credit r L d u

theorem later {e : Nat} (a : d ≤ e) : credit r L e u ≤ credit r L d u :=
  Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ a) _)

theorem Divided.singleton (a : Ready r L u) : Divided r L d f u [u] := by
  refine ⟨.single _,?_,?_,?_⟩
  · intro v h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨a,Nat.le_refl _,Nat.le_add_right ..⟩
  · simpa only [sumOf_cons,sumOf_nil,Nat.add_zero] using
      (later (r:=r) (L:=L) (u:=u) (Nat.le_add_right d f))
  simp

theorem Divided.len (a : Divided r L d f u xs) (room : 1024*(d+f) < L) :
    xs.length ≤ credit r L d u := by
  have t (xs : List (Patch G)) : xs.length ≤ sumOf (credit r L (d+f)) xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := credit_pos (u:=x) (r:=r) room
      rw [List.length_cons,sumOf_cons]; omega
  exact Nat.le_trans (t _) a.spent

theorem Divided.join (a : Divided r L (d+1) f v xs) (b : Divided r L (d+1) f w ys)
    (scale : Scale r L) (room : 1024*(d+(f+1)) < L) (t : Turn r L u (some (v,w)))
    (s : Separated u v w) (h : Common u v w) : Divided r L d (f+1) u (xs++ys) := by
  have add := t.split_credit (d:=d) scale (by omega)
  refine ⟨a.members.join b.members h.cover s,?_,?_,?_⟩
  · intro z m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨p,q,g⟩ := a.target z l
      exact ⟨p,Nat.le_trans q h.left,by have := h.fewL; omega⟩
    obtain ⟨p,q,g⟩ := b.target z r
    exact ⟨p,Nat.le_trans q h.right,by have := h.fewR; omega⟩
  · rw [show d+(f+1) = d+1+f by omega,sumOf_append]
    exact Nat.le_trans (Nat.add_le_add a.spent b.spent) add
  rw [List.length_append,Nat.mul_add,Nat.succ_mul]
  have p := Nat.mul_le_mul_left f add
  rw [Nat.mul_add] at p
  have := a.count
  have := b.count
  have := t.large (d:=d) (by omega)
  omega

def rate (k : Nat) := base k ^ 70 + 8

theorem local_cost (u : Patch G) (s : Scale r L) (room : 7*u.p.h+2 < 2^k)
    (d : Nat) (enough : 1024*d < L) :
    (step r L k u).work+2*credit r L d u+5 ≤ rate k * credit r L d u := by
  have now := Nat.le_trans (step_spec s room).2
    (Nat.mul_le_mul_left _ (credit_size (r:=r) enough))
  have := credit_pos (u:=u) (r:=r) enough
  rw [rate,Nat.add_mul]; omega

theorem refine_spec (s : Scale r L) (room : 7*u.p.h+2 < 2^k)
    (enough : 1024*(d+f) < L) (fuel : level r k u < f) :
    let z := refineAt r L k f u
    Divided r L d f u z.out ∧ z.work ≤ f*(rate k * credit r L d u) := by
  induction f generalizing u d with
  | zero => omega
  | succ f ih =>
    have t := (step_spec s room).1
    have now := local_cost u s room d (by omega)
    rw [refineAt,Nat.succ_mul]
    cases e : (step r L k u).out with
    | none =>
      rw [e] at t
      cases t with
      | done ready =>
        simp only [e]
        exact ⟨.singleton ready,by omega⟩
    | some pair =>
      obtain ⟨v,w⟩ := pair
      rw [e] at t
      obtain ⟨base,a,b⟩ := t.fall room
      have after : 1024*(d+1+f) < L := by omega
      obtain ⟨l,cl⟩ := ih (u:=v) (by have := base.left; omega) after (by omega)
      obtain ⟨p,cp⟩ := ih (u:=w) (by have := base.right; omega) after (by omega)
      simp only [e]
      refine ⟨l.join p s enough t (step_separated e) base,?_⟩
      have add := t.split_credit (d:=d) s (by omega)
      have := l.len after
      have bound := Nat.mul_le_mul_left f (Nat.mul_le_mul_left (rate k) add)
      rw [Nat.mul_add,Nat.mul_add] at bound
      omega

end Carve
end Diameter
