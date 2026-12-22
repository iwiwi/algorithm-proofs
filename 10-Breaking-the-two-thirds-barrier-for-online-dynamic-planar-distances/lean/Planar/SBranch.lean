module
public import Planar.SArithmetic

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell

universe u v
variable {I : Type u} {J : Type v} {G : Ctx I} {X Y Z : I → Cell} {t : I → Nat}
    {P Q : I → Bool} {x y z : I → Nat} {r : J → I}

def on (G : Ctx I) (P : I → Prop) := G.use (Subtype.val : Subtype P → I)

theorem branch (p : G.Test P)
    (a : (G.on (fun i => P i = true)).Paid (fun i => X i) (fun i => t i))
    (b : (G.on (fun i => P i = false)).Paid (fun i => X i) (fun i => t i)) :
    G.Paid X t := by
  obtain ⟨s,u,c⟩ := p
  obtain ⟨q,v,h⟩ := a
  obtain ⟨z,w,g⟩ := b
  refine ⟨.test s q z,u+(v+w)+1+1,fun i => ?_⟩
  obtain ⟨k,e,f⟩ := c i
  cases t₁ : P i with
  | true =>
    obtain ⟨m,d,l⟩ := h ⟨i,t₁⟩
    have le := Nat.le_trans (show m ≤ G.scale v i * (t i+1) from l)
      (Nat.mul_le_mul_right _ (G.scale_mono (Nat.le_add_right v w) i))
    exact ⟨_,.yes e (by simp [t₁]) d,join_op _ _ f le (Nat.zero_le _) (Nat.le_refl _)⟩
  | false =>
    obtain ⟨m,d,l⟩ := g ⟨i,t₁⟩
    have le := Nat.le_trans (show m ≤ G.scale w i * (t i+1) from l)
      (Nat.mul_le_mul_right _ (G.scale_mono (Nat.le_add_left w v) i))
    exact ⟨_,.no e (by simp [t₁]) d,join_op _ _ f le (Nat.zero_le _) (Nat.le_refl _)⟩

theorem sides (p : G.Test P)
    (a : (G.on (fun i => P i = true)).Fast (fun i => X i))
    (b : (G.on (fun i => P i = false)).Fast (fun i => X i)) : G.Fast X :=
  branch p a b

theorem cond (p : G.Test P) (a : G.Fast X) (b : G.Fast Y) :
    G.Fast (fun i => if P i then X i else Y i) := by
  apply sides p
  · refine (a.use Subtype.val).same ?_
    intro i
    simp [i.property]
  · refine (b.use Subtype.val).same ?_
    intro i
    simp [i.property]

theorem Test.same (p : G.Test P) (e : ∀ i, P i = Q i) : G.Test Q := (funext e) ▸ p

theorem Test.neg (p : G.Test P) : G.Test (fun i => !(P i)) :=
  Test.same (Fast.empty p) (fun _ => bit_nil _)

theorem Test.and (p : G.Test P) (a : G.Test Q) :
    G.Test (fun i => P i && Q i) :=
  Fast.same (cond p a G.null) (by intro i;dsimp only;cases P i <;> rfl)

theorem Test.or (p : G.Test P) (a : G.Test Q) :
    G.Test (fun i => P i || Q i) :=
  Fast.same (cond p (Test.const G true) a) (by intro i;dsimp only;cases P i <;> rfl)

theorem Idx.le (h : G.Idx x) (k : G.Idx y) : G.Test (fun i => decide (x i ≤ y i)) :=
  (k.lt h).neg.same (by intro i; apply Bool.eq_iff_iff.mpr; simp)

theorem Idx.choose (p : G.Test P) (h : G.Idx x) (k : G.Idx y) :
    G.Idx (fun i => if P i then x i else y i) :=
  ⟨(cond p h.1 k.1).same (by intro i;dsimp only;split <;> rfl),
    Word.select h.2 k.2 (by intro i;dsimp only;split <;> simp)⟩

/-- A change of inputs that can itself be realized in logarithmic power time. -/
structure Access (G : Ctx I) (H : Ctx J) (f : J → I) : Prop where
  size : ∀ j, H.size j = G.size (f j)
  env : H.Fast (fun j => G.env (f j))

variable {H : Ctx J}
theorem Access.cast {H : Ctx J} (a : Access G H r) :
    H.shift (fun j => G.env (r j)) = G.use r := by
  cases G;cases H;unfold shift use;congr
  exact funext a.size

theorem Paid.pull (p : G.Paid X t) (a : Access G H r) :
    H.Paid (fun j => X (r j)) (fun j => t (r j)) :=
  a.env.thenPay (by rw [a.cast];exact p.use r)

theorem Fast.pull (p : G.Fast X) (a : Access G H r) :
    H.Fast (fun j => X (r j)) := Paid.pull p a

theorem Small.pull (p : G.Small x) (a : Access G H r) :
    H.Small (fun j => x (r j)) := by
  obtain ⟨e,h⟩ := p
  exact ⟨e,fun i => by unfold scale log;rw [a.size];exact h _⟩

theorem Count.pull (p : G.Count x) (a : Access G H r) :
    H.Count (fun j => x (r j)) := Small.pull (x:=fun i => bits (x i)) p a

theorem Idx.pull (p : G.Idx x) (a : Access G H r) :
    H.Idx (fun j => x (r j)) := ⟨p.1.pull a,p.2.pull a⟩

theorem Test.pull (p : G.Test P) (a : Access G H r) :
    H.Test (fun j => P (r j)) := Fast.pull (X:=fun i => bit (P i)) p a

theorem Access.comp {K : Type v} {M : Ctx K} {s : K → J}
    (a : Access G H r) (b : Access H M s) : Access G M (fun k => r (s k)) :=
  ⟨fun k => (b.size k).trans (a.size _),a.env.pull b⟩

theorem extend_access (G : Ctx I) (f : J → I) (Y : J → Cell) :
    Access G ((G.use f).extend Y) f := ⟨fun _ => rfl,prior _ _⟩

end Planar.SCPU.Ctx
