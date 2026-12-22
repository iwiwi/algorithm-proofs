module

public import RangeMode.BandVote

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Layer (q : Common) where
  p : Ladder.Span
  eqB : p.B=q.B
  eqQ : p.Q=q.Q
  D : Nat
  H : Nat
  charge : Nat
  size : List Nat → Nat
  write : List Nat → Mem
  vote : Prefixes → Keys → Mem → Bool → Nat → Nat → Work Best
  ok : ∀ {A : List Nat} {m : Mem} {i j : Nat},
    A.length < q.Q*q.B → i ≤ j → j < q.Q → Agrees (size A) m (write A) → ∀ left,
    Wins q.B D H charge p A i j (Strip.block left i j) (vote (q.P A) (q.p.key A) m left i j)

namespace Strip

def layer {q : Common} (z : Strip q) : Layer q :=
  ⟨z.p,z.eqB,z.eqQ,z.D,0,charge q,z.size,z.write,z.vote,vote_ok⟩

end Strip

/-- The last layer uses the common high-frequency index. -/
structure Rim (q : Common) where
  p : Ladder.Span
  eqB : p.B=q.B
  eqQ : p.Q=q.Q
  eqU : p.u=q.s.w

namespace Rim
variable {q : Common} {z : Rim q}

def select (z : Rim q) (P : Prefixes) (g : Nat) : Mask :=
  fun k => decide (0 < score P (g*z.p.u) ((g+1)*z.p.u) k)

theorem small (z : Rim q) (A : List Nat) (g : Nat) : q.s.Small (z.select (q.P A) g) := by
  have hv := Base.votes (p := q.p) (U := q.s.U) (Nat.le_refl _) A
    (Nat.mul_le_mul_right z.p.u (Nat.le_succ g))
  rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hv
  unfold Screen.Small select
  rw [Nat.succ_mul]
  apply Nat.le_trans hv
  rw [z.eqU,Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by decide)

def listSize (z : Rim q) := z.p.z.q*q.s.listSize
def size (z : Rim q) (A : List Nat) := z.listSize+q.words A
def write (z : Rim q) (A : List Nat) :=
  append z.listSize (pack q.s.listSize fun g => q.s.codes (z.select (q.P A) g)) (q.write A)

def vote (z : Rim q) (P : Prefixes) (K : Keys) (m : Mem) (left : Bool) (i j : Nat) :=
  q.vote P K (view m z.listSize) (view m (Strip.block left i j/z.p.u*q.s.listSize)) i j

theorem vote_ok {A : List Nat} {i j : Nat} {m : Mem}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hm : Agrees (z.size A) m (z.write A)) (left : Bool) :
    Wins q.B q.s.U q.engine.d q.time z.p A i j (Strip.block left i j)
      (z.vote (q.P A) (q.p.key A) m left i j) := by
  let u := Strip.block left i j
  have hu : u < q.Q := by
    cases left <;> simp only [u,Strip.block,Strip.point,Strip.endpoint] <;> split <;> omega
  have hx : u/z.p.u < z.p.z.q := Ladder.Span.covers (by rw [z.eqQ]; exact hu)
  have he := Common.vote_ok hn hij hj (z.small A (u/z.p.u)) (right_part hm) (pack_at (left_part hm) hx)
  refine ⟨he.time,he.fits,?_,?_⟩
  · intro hh
    exact he.exact _ q.engine.within hh (topKey A (i*q.B) (j*q.B)) rfl (fun _ hk _ => Or.inr hk)
  · intro h x hf hs
    apply he.exact _ (Nat.le_refl _) h x hf
    intro k _ hk
    left
    rw [select,decide_eq_true_eq,hk _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _))]
    rw [← z.eqB]; exact hs

def layer (z : Rim q) : Layer q :=
  ⟨z.p,z.eqB,z.eqQ,q.s.U,q.engine.d,q.time,z.size,z.write,z.vote,vote_ok⟩

end Rim

end RangeMode.Band
