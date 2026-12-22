module
public import Planar.SBranch

@[expose] public section

namespace Planar.SCPU
open Cell

universe u
inductive Kids (I : Type u) where
  | zero
  | one (i : I)
  | two (i j : I)

namespace Kids
variable {I : Type u}

def load (v : I → Cell) : Kids I → Cell
  | .zero => .nil
  | .one j => .pair (v j) .nil
  | .two j k => .pair (v j) (.pair (v k) .nil)

def work (s : I → Nat) : Kids I → Nat
  | .zero => 0
  | .one j => s j
  | .two j k => s j+s k

end Kids

namespace Ctx
variable {I : Type u} {G : Ctx I} {s t : I → Nat} {X Y : I → Cell}

def packet (Y : I → Cell) (d : I → Kids I) (v : I → Cell) (i : I) :=
  pair (Y i) (Kids.load v (d i))

theorem recursion (d : I → Kids I)
    (enter : G.Paid (packet Y d G.env) s)
    (leave : (G.shift (packet Y d X)).Paid X s)
    (allow : ∀ i, s i+1+Kids.work t (d i) ≤ t i)
    (same : ∀ i, match d i with
      | .zero => True
      | .one j => G.size j = G.size i
      | .two j k => G.size j = G.size i ∧ G.size k = G.size i) :
    G.Paid X t := by
  obtain ⟨p,a,h⟩ := enter
  obtain ⟨q,b,g⟩ := leave
  let e := a+b+1+5+1
  have all (i) : ∃ z, Run (.walk p q) (G.env i) (X i) z ∧ z ≤ G.scale e i * t i := by
    suffices aux : ∀ k i, t i < k → ∃ z, Run (.walk p q) (G.env i) (X i) z ∧
        z ≤ G.scale e i * t i from aux _ _ (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => intro i h;omega
    | succ k ih =>
      intro i low
      obtain ⟨m,left,u⟩ := h i
      obtain ⟨n,right,v⟩ := g i
      change n ≤ G.scale b i * (s i+1) at v
      change Run q (packet Y d X i) _ n at right
      have sum : m+n+6 ≤ G.scale e i * (s i+1) := by
        have j := Nat.mul_le_mul_right (s i+1) (G.join a b i)
        have v₁ := Nat.mul_le_mul_right (s i+1) (G.join (a+b+1) 5 i)
        have v₂ := Nat.le_mul_of_pos_right (G.scale 5 i) (Nat.succ_pos (s i))
        have n₁ := G.units 5 i
        rw [Nat.add_mul] at j v₁
        rw [Nat.succ_eq_add_one] at v₂
        unfold e;omega
      have c := allow i
      have u := same i
      have z := Nat.mul_le_mul_left (G.scale e i) c
      rw [Nat.mul_add] at z
      unfold packet at left right
      cases h₁ : d i with
      | zero =>
        rw [h₁,Kids.work] at z
        rw [h₁,Kids.load] at left right
        rw [Nat.mul_zero] at z
        exact ⟨_,.leaf left right,by omega⟩
      | one j =>
        rw [h₁,Kids.work] at c z
        rw [h₁,Kids.load] at left right
        rw [h₁] at u
        change G.size j = G.size i at u
        obtain ⟨l,r,w⟩ := ih j (by omega)
        rw [show G.scale e j = G.scale e i by simp [scale,log,u]] at w
        exact ⟨_,.one left r right,by omega⟩
      | two j l =>
        rw [h₁,Kids.work] at c z
        rw [h₁,Kids.load] at left right
        rw [h₁] at u
        change G.size j = G.size i ∧ G.size l = G.size i at u
        obtain ⟨k₁,r₁,w₁⟩ := ih j (by omega)
        obtain ⟨k₂,r₂,w₂⟩ := ih l (by omega)
        rw [show G.scale e j = G.scale e i by simp [scale,log,u.1]] at w₁
        rw [show G.scale e l = G.scale e i by simp [scale,log,u.2]] at w₂
        rw [Nat.mul_add (G.scale e i) (t j)] at z
        exact ⟨_,.two left r₁ r₂ right,by omega⟩
  refine ⟨.walk p q,e,fun i => ?_⟩
  obtain ⟨k,h,b⟩ := all i
  exact ⟨k,h,Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

end Ctx

namespace Ctx
variable {I : Type u} {G : Ctx I} {s t : I → Nat} {X : I → Cell} {P : I → Bool}

theorem iterate (h : G.Test P) (next : {i // P i = true} → I)
    (move : (G.on (fun i => P i = true)).Paid
      (fun j => G.env (next j)) (fun j => s j))
    (finish : (G.on (fun i => P i = false)).Paid (fun j => X j) (fun j => s j))
    (eq : ∀ j : {i // P i = true}, X j = X (next j))
    (same : ∀ j, G.size (next j) = G.size j)
    (pay : ∀ j : {i // P i = true}, s j+1+t (next j) ≤ t j)
    (base : ∀ i, P i = false → s i+1 ≤ t i) :
    G.Paid X t := by
  let d : I → Kids I := fun i => if p : P i = true then .one (next ⟨i,p⟩) else .zero
  let Y := fun i => if P i then nil else X i
  apply recursion (Y:=Y) (s:=s) d
  · apply branch h
    · let H := G.on (fun i => P i = true)
      apply Paid.same ((H.null.paid _).pair (move.pair (H.null.paid _)))
      intro j
      simp [packet,d,Kids.load,Y,j.property]
    · let H := G.on (fun i => P i = false)
      apply Paid.same (finish.pair (H.null.paid _))
      intro j
      simp [packet,d,Kids.load,Y,j.property]
  · let H := G.shift (packet Y d X)
    apply Fast.paid
    apply Fast.same (cond H.here.right.empty H.here.left H.here.right.left)
    intro i
    by_cases p : P i = true
    · simp [H,shift,packet,Y,d,p,Kids.load,eq ⟨i,p⟩]
    · simp [H,shift,packet,Y,d,p,Kids.load]
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p,Kids.work] using pay ⟨i,p⟩
    · simpa only [d,dite_eq_right p,Kids.work,Nat.add_zero] using base i (by simpa using p)
  · intro i
    by_cases p : P i = true
    · simpa only [d,dite_eq_left p] using same ⟨i,p⟩
    · simp [d,p]

theorem whileFast (h : G.Test P) (next : {i // P i = true} → I)
    (move : (G.on (fun i => P i = true)).Fast (fun j => G.env (next j)))
    (finish : (G.on (fun i => P i = false)).Fast (fun j => X j))
    (eq : ∀ j : {i // P i = true}, X j = X (next j))
    (same : ∀ j, G.size (next j) = G.size j)
    (pay : ∀ j, t (next j) < t j) :
    G.Paid X t := by
  have bound : G.Bound (fun i => t i + 1) t := ⟨0,by simp [scale]⟩
  apply Paid.weaken _ bound
  exact iterate (s:=fun _ => 0) h next move finish eq same
    (by intro j;have k := pay j;dsimp;omega) (fun _ _ => Nat.succ_pos _)

end Ctx

end Planar.SCPU
