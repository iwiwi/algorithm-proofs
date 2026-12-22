module
public import Planar.SBudget

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
universe u v
variable {I : Type u} {J : Type v} {G : Ctx I} {s t w : I → Nat}
    {X Y Z : I → Cell} {a b e f m n k : Nat}

theorem join_op (G : Ctx I) (i : I) (p : m ≤ G.scale a i * (e+1))
    (q : n ≤ G.scale b i * (f+1)) (l : e ≤ k) (r : f ≤ k) :
    m+n+1 ≤ G.scale (a+b+1+1) i * (k+1) := by
  have p₁ := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.succ_le_succ l))
  have q₁ := Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.succ_le_succ r))
  have t₁ := Nat.mul_le_mul_right (k+1) (G.join a b i)
  have t₂ := Nat.mul_le_mul_right (k+1) (G.join (a+b+1) 0 i)
  rw [Nat.add_mul] at t₁ t₂
  have pos : 0 < G.scale 0 i*(k+1) := Nat.mul_pos (G.pos _ _) (Nat.succ_pos _)
  simp only [Nat.succ_eq_add_one,Nat.add_zero] at p₁ q₁ t₂
  omega

theorem Paid.same (p : G.Paid X t) (h : ∀ i, X i = Y i) : G.Paid Y t :=
  (funext h) ▸ p

theorem Fast.same (p : G.Fast X) (h : ∀ i, X i = Y i) : G.Fast Y :=
  Paid.same p h

theorem Paid.pair (p : G.Paid X t) (q : G.Paid Y t) :
    G.Paid (fun i => .pair (X i) (Y i)) t := by
  obtain ⟨p,a,u⟩ := p
  obtain ⟨q,b,v⟩ := q
  refine ⟨p.both q,a+b+1+1,fun i => ?_⟩
  obtain ⟨m,h,r⟩ := u i
  obtain ⟨n,g,l⟩ := v i
  exact ⟨_,h.both g,join_op _ _ r l (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Paid.next (p : G.Paid X t) (q : (G.shift X).Paid Y t) : G.Paid Y t := by
  obtain ⟨p,a,u⟩ := p
  obtain ⟨q,b,v⟩ := q
  refine ⟨p.seq q,a+b+1+1,fun i => ?_⟩
  obtain ⟨m,h,r⟩ := u i
  obtain ⟨n,g,l⟩ := v i
  exact ⟨_,h.seq g,join_op G i r (show n ≤ G.scale b i * (t i+1) from l)
    (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Paid.lower (p : G.Paid X s) (q : (G.shift X).Paid Y t)
    (l : ∀ i, s i ≤ w i) (r : ∀ i, t i ≤ w i) : G.Paid Y w :=
  (p.le l).next (q.le r)

theorem Paid.op (p : G.Paid X t) (o : Op) (h : G.Small (fun i => o.price (X i))) :
    G.Paid (fun i => o.out (X i)) t := by
  obtain ⟨a,u⟩ := h
  refine p.next ⟨.op o,a,fun i => ⟨_,.op o _,?_⟩⟩
  exact Nat.le_trans (u i) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem Paid.left (p : G.Paid X t) : G.Paid (fun i => (X i).head) t :=
  p.op .left (Small.const _ 1)

theorem Paid.right (p : G.Paid X t) : G.Paid (fun i => (X i).tail) t :=
  p.op .right (Small.const _ 1)

theorem here (G : Ctx I) : G.Fast G.env :=
  ⟨.op .keep,0,fun i => ⟨_,.op ..,by simp [Op.price,scale]⟩⟩

theorem Fast.pair (p : G.Fast X) (q : G.Fast Y) :
    G.Fast (fun i => .pair (X i) (Y i)) := Paid.pair p q

theorem Fast.next (p : G.Fast X) (q : (G.shift X).Fast Y) : G.Fast Y := Paid.next p q

theorem Fast.thenPay (p : G.Fast X) (q : (G.shift X).Paid Y t) : G.Paid Y t :=
  (p.paid _).next q

theorem Paid.thenFast (p : G.Paid X t) (q : (G.shift X).Fast Y) : G.Paid Y t :=
  p.next (q.paid _)

theorem Fast.left (p : G.Fast X) : G.Fast (fun i => (X i).head) := Paid.left p
theorem Fast.right (p : G.Fast X) : G.Fast (fun i => (X i).tail) := Paid.right p
theorem Fast.empty (p : G.Fast X) : G.Test (fun i => (X i).nilp) :=
  Paid.op p .empty (Small.const _ _)
theorem Fast.pairp (p : G.Fast X) : G.Test (fun i => (X i).pairp) :=
  Paid.op p .record (Small.const _ _)

theorem null (G : Ctx I) : G.Fast (fun _ => nil) :=
  Paid.op G.here .null (Small.const _ _)

theorem Fast.add (p : G.Fast X) : G.Fast (fun i => .pair (G.env i) (X i)) :=
  G.here.pair p

theorem Paid.extend (p : G.Paid X t) : G.Paid (fun i => .pair (G.env i) (X i)) t :=
  (G.here.paid _).pair p

theorem prior (G : Ctx I) (X : I → Cell) : (G.extend X).Fast G.env :=
  (G.extend X).here.left

theorem localVal (G : Ctx I) (X : I → Cell) : (G.extend X).Fast X :=
  (G.extend X).here.right

theorem Fast.ext (p : G.Fast X) (Z : I → Cell) : (G.extend Z).Fast X :=
  (G.prior Z).next p

theorem Fast.bind (p : G.Fast X) (q : (G.extend X).Fast Y) : G.Fast Y :=
  p.add.next q

theorem Paid.bind (p : G.Paid X t) (q : (G.extend X).Paid Y t) : G.Paid Y t :=
  p.extend.next q

theorem Paid.finish (p : G.Paid X t) (q : (G.extend X).Fast Y) : G.Paid Y t :=
  p.extend.thenFast q

end Planar.SCPU.Ctx
