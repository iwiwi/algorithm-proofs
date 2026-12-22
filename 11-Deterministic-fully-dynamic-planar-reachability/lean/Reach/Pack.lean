module
public import Reach.Apart

@[expose] public section

/-! A finite disjoint family of spherical maps supports a
single deletion law. Isolated labels need no component at all. -/
namespace Reach.Patch
open Flux Decrement Cost
variable {V E : Type} {p : Ends V E} {S T A B O N : PredV E} {w n : Nat}
    {e : E}

theorem drop_left (q : ¬B e) :
    Free.remove (Free.unite A B) e = Free.unite (Free.remove A e) B := by
  funext f; apply propext
  exact ⟨fun m => m.1.elim (fun a => .inl ⟨a,m.2⟩) Or.inr,
    fun m => m.elim (fun h => ⟨.inl h.1,h.2⟩) (fun b => ⟨.inr b,fun r => q (r ▸ b)⟩)⟩

theorem drop_right (q : ¬A e) :
    Free.remove (Free.unite A B) e = Free.unite A (Free.remove B e) := by
  funext f; apply propext
  exact ⟨fun m => m.1.elim Or.inl (fun b => .inr ⟨b,m.2⟩),
    fun m => m.elim (fun a => ⟨.inl a,fun r => q (r ▸ a)⟩) (fun h => ⟨.inr h.1,h.2⟩)⟩

theorem Loss.left (h : Loss O N e) (T : PredV E) : Loss (Free.unite O T) (Free.unite N T) e :=
  ⟨fun _ u => u.1.imp (fun a => h.stays _ ⟨a,u.2⟩) id,
    h.gains.sub (Nat.le_refl _) (fun _ u =>
      ⟨u.1.resolve_right (fun m => u.2 (.inr m)),fun m => u.2 (.inl m)⟩)⟩

theorem Loss.right (h : Loss O N e) (T : PredV E) : Loss (Free.unite T O) (Free.unite T N) e :=
  ⟨fun _ u => u.1.imp id (fun a => h.stays _ ⟨a,u.2⟩),
    h.gains.sub (Nat.le_refl _) (fun _ u =>
      ⟨u.1.resolve_left (fun m => u.2 (.inl m)),fun m => u.2 (.inr m)⟩)⟩

theorem Law.combine (l : Law p w S) (r : Law p w T) (d : Apart p S T) :
    Law p w (Free.unite S T) := by
  obtain ⟨f,⟨a,u⟩,v,x⟩ := l
  obtain ⟨g,⟨b,k⟩,z,y⟩ := r
  let ok : PredV E → PredV E → Prop :=
    fun H N => ∃ A B O M, f A O ∧ g B M ∧ H = Free.unite A B ∧ N = Free.unite O M
  refine ⟨ok,⟨_,_,_,_,_,u,k,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨A,B,O,M,h,i,rfl,rfl⟩
    obtain ⟨c,t⟩ := v _ _ h
    obtain ⟨b',s⟩ := z _ _ i
    exact ⟨fun e m => m.imp (c e) (b' e),t.combine s (d.shrink c b')⟩
  · rintro _ _ e ⟨A,B,O,M,h,i,rfl,rfl⟩ (m|m)
    · have dis := d.shrink (v _ _ h).1 (z _ _ i).1
      obtain ⟨N,q,u⟩ := x _ _ e h m
      rw [drop_left (dis.excl _ m)]
      exact ⟨_,⟨_,_,_,_,q,i,rfl,rfl⟩,u.left M⟩
    · have dis := d.shrink (v _ _ h).1 (z _ _ i).1
      obtain ⟨N,q,u⟩ := y _ _ e i m
      rw [drop_right (dis.flip.excl _ m)]
      exact ⟨_,⟨_,_,_,_,h,q,rfl,rfl⟩,u.right O⟩

inductive Packing (p : Ends V E) (n : Nat) : PredV E → Prop where
  | nil : Packing p n (fun _ => False)
  | one {Y F : Type} [DecidableEq Y] [DecidableEq F]
      {q : Ends Y E} {d : Ends F E} {i : Y → V} {U : List Y} {L : List E} {D : List F} :
      Sphere q d L U D → Cubic q L → U.length ≤ n →
      Include q p (fun e => e ∈ L) i → Packing p n (fun e => e ∈ L)
  | union {S T : PredV E} : Packing p n S → Packing p n T → Apart p S T →
      Packing p n (Free.unite S T)

theorem size_limit {f n : Nat} (q : f ≤ 2*(n+2)) : limit f (radius n) ≤ 1+4*radius n := by
  have t := (square n).1
  rw [Nat.pow_two] at t
  have h : f / radius n ≤ 2*radius n := by
    apply Nat.le_of_mul_le_mul_right _ (radius_pos n)
    rw [Nat.mul_assoc]
    have := Nat.div_mul_le_self f (radius n)
    omega
  unfold limit; omega

theorem Packing.law [DecidableEq E] [Inhabited E] (h : Packing p n S) :
    Law p (1+4*radius n) S := by
  induction h with
  | nil => exact empty _ _
  | one s c b u =>
    have l := u.lift_law (law_of_snapshot s c (radius_pos n))
    exact l.larger (size_limit (Nat.le_trans (Thirds.counts s c).2 (by omega)))
  | union _ _ d l r => exact l.combine r d

end Reach.Patch
