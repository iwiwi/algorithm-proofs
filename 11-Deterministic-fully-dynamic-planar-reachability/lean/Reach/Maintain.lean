module
public import Reach.SwapTree

@[expose] public section

/-! Augment the online controller with a hierarchy. The live
support only has to fit a subcubic finite edge list on the pool. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}
open Patch
variable {s z : Live E} {N w : Nat}

def small (p : Ends V E) (t : PredV E) :=
  ∃ L, List.Nodup L ∧ Cubic p L ∧ ∀ e, t e → e ∈ L

def tracks (p : Ends V E) (U : List V) (t : PredV E) (B : V → VertexTree V) :=
  ∃ L, Pool p L U ∧ t = member L ∧ History p L U.length B

theorem list_tree (u : Universe U) (h : Managed p w s) (c : small p s.live) :
    ∃ L, Pool p L U ∧ s.tree = member L := by
  classical
  obtain ⟨L,d,g,x⟩ := c
  let keep (e : E) := decide (s.tree e)
  have eq : s.tree = member (L.filter keep) := by
    funext e
    apply propext
    exact ⟨fun t => List.mem_filter.mpr ⟨x _ (h.subset _ t),decide_eq_true t⟩,
      fun v => of_decide_eq_true (List.mem_filter.mp v).2⟩
  refine ⟨_,⟨u,d.filter keep,eq ▸ h.acyclic,?_⟩,eq⟩
  intro v
  rw [star_filter]
  exact Nat.le_trans (List.length_filter_le _ _) (g _)

theorem begin_run (u : Universe U) (h : Managed p w s) (c : small p s.live) :
    ∃ B, tracks p U s.tree B := by
  obtain ⟨L,P,d⟩ := list_tree u h c
  obtain ⟨B,r,_⟩ := initial P
  exact ⟨_,_,P,d,r⟩

theorem maintain {o : Operation E} (a : tracks p U s.tree B)
    (op : Change s o z) (h : Managed p w z) (c : small p z.live) :
    ∃ C, tracks p U z.tree C ∧ Budget (diff B C) (2*toll U.length) := by
  obtain ⟨L,P,t,r⟩ := a
  obtain ⟨M,Q,d⟩ := list_tree P.all h c
  have less := op.lose
  have more := op.gain
  rw [t,d] at less more
  obtain ⟨C,g,u⟩ := swap P Q less more r
  exact ⟨_,⟨_,Q,d,g⟩,u⟩

structure Controller (p : Ends V E) (U : List V) (w : Nat) (S : PredV E) (s : Live E)
    (B : V → VertexTree V) (next : Live E → Operation E → Live E)
    (inv : Live E → Prop) (chooseTree : Live E → (V → VertexTree V) → Operation E → V → VertexTree V)
    : Prop extends Phase p S w s next inv where
  starts : tracks p U s.tree B
  move : ∀ z C o, inv z → tracks p U z.tree C → small p (next z o).live →
    tracks p U (next z o).tree (chooseTree z C o) ∧ Budget (diff C (chooseTree z C o)) (2*toll U.length)

theorem online (u : Universe U) {S : PredV E} {next : Live E → Operation E → Live E}
    {inv : Live E → Prop} (h : Phase p S w s next inv) (t : small p S) :
    ∃ B step, Controller p U w S s B next inv step := by
  rw [← h.start] at t
  obtain ⟨B,b⟩ := begin_run u (h.valid _ h.init) t
  have make (z : Live E) (C : V → VertexTree V) (o) :
      ∃ D, inv z → tracks p U z.tree C → small p (next z o).live →
      tracks p U (next z o).tree D ∧ Budget (diff C D) (2*toll U.length) := by
    by_cases d : inv z ∧ tracks p U z.tree C ∧ small p (next z o).live
    · obtain ⟨m,l⟩ := h.step z o d.1
      obtain ⟨D,g⟩ := maintain d.2.1 l (h.valid _ m) d.2.2
      exact ⟨D,fun _ _ _ => g⟩
    exact ⟨C,fun a b c => (d ⟨a,b,c⟩).elim⟩
  exact ⟨_,fun z C o => (make z C o).choose,h,b,fun z C o => (make z C o).choose_spec⟩

end Reach.Pairs
