module
public import Planar.HCall

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit Target
variable {D E x y : Nat}

def ceiling (a : Problem D E) := a.n + a.r + a.fee

theorem response_le (a : Problem D E) (w : Weights a.m) (x y : Fin a.n) :
    encode (a.response w x y) ≤ a.fee := by
  unfold Problem.response Site.response QArtificial.decode
  split
  · rename_i h;exact h
  exact Nat.zero_le _

theorem tape_price (D E) : ∃ e, ∀ (a : Problem D E) (w : Weights a.m), a.legal w →
    (Feed.tape (tape a.g w)).price + bits 0 ≤ (a.n+2)^e := by
  let G := Opening.ctx D E
  have b : G.prepare.Modest Opening.a := G.preparing
  have r := b.total
  have m := (Ctx.Small.const G.prepare 3).add ((Ctx.Small.const _ 5).mul r)
  have h := (Ctx.Small.add b ((Ctx.Small.const _ 2).mul r)).add (Ctx.Small.pow b E)
  have t : G.prepare.Small (fun i => (tape i.a.g i.w).weight) :=
    (m.add (Ctx.Small.mul h.count m)).le (fun i => i.a.tape_size i.l)
  obtain ⟨e,k⟩ := Ctx.polynomial_iff.mpr
    (((Ctx.Small.const G.prepare 3).mul t).add (Ctx.Small.const _ (bits 0)))
  exact ⟨e, fun a w l => k ⟨a,w,l⟩⟩

theorem bit_mono (h : x ≤ y) : bits x ≤ bits y := Nat.add_le_add_right (log_mon h) _

theorem io_price (D E) : ∃ h, ∀ (a : Problem D E) x y z,
    x ≤ ceiling a → y ≤ ceiling a → z ≤ ceiling a →
      2*(Feed.pair x y).price + bits z + 3 ≤ lg h a.n := by
  let G : Ctx (Problem D E) := ⟨Problem.n,fun _ => nil⟩
  have r : G.Sized id := G.count_size
  have t : G.Count (fun a => a.fee) :=
    (((r.h.add r).add (Ctx.Count.const G 1)).mul (G.count_size.pow E)).add (Ctx.Count.const G 1)
  have v : G.Count ceiling := (Ctx.Count.add r r.total).add t
  have c : G.Small (fun a => bits (ceiling a)) := v
  obtain ⟨e,w⟩ := (((Ctx.Small.const G 6).mul
    (((Ctx.Small.const G 2).add c).add c)).add c).add (Ctx.Small.const _ 3)
  refine ⟨e,fun a x y z l u j => ?_⟩
  refine Nat.le_trans ?_ (w a)
  simp only [Feed.price,io]
  have := bit_mono l;have := bit_mono u;have := bit_mono j;omega

structure Size (D E : Nat) where
  input : Nat
  outer : Nat
  first : ∀ (a : Problem D E) (w : Weights a.m), a.legal w →
    (Feed.tape (tape a.g w)).price + bits 0 ≤ (a.n+2)^input
  edit : ∀ (a : Problem D E) (e : Fin a.m) (v : Nat), v ≤ a.W →
    2*(Feed.pair e.val v).price + bits 0 + 3 ≤ lg outer a.n
  query : ∀ (a : Problem D E) (w : Weights a.m) (x y : Fin a.n),
    2*(Feed.pair x.val y.val).price + bits (encode (a.response w x y)) + 3 ≤ lg outer a.n

theorem size (D E) : Nonempty (Size D E) := by
  obtain ⟨i,k⟩ := tape_price D E
  obtain ⟨e,q⟩ := io_price D E
  refine ⟨⟨i,e,k,?_,?_⟩⟩
  · intro a j v h
    exact q a _ _ 0 (by unfold ceiling Problem.r;omega)
      (by have := a.large;unfold ceiling;omega) (Nat.zero_le _)
  intro a w x y
  exact q a _ _ _ (by unfold ceiling;omega) (by unfold ceiling;omega)
    (by have := response_le a w x y;unfold ceiling;omega)

end Planar.SCPU.Heap
