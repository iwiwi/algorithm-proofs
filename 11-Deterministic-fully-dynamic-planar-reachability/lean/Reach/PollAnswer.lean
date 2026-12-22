module
public import Reach.PollJoin

@[expose] public section

/-! Full archive invariant for a phase. A read appends its two endpoints temporarily and discards all writes afterwards. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

def batch (g : Source) (R h : Nat) :=
  Rails.bank (Apex.rows g) (Apex.marks g R) (mask g []) (h+1)

def ledger (g : Source) (R a b h : Nat) : List Cmd → Rails.Overlay
  | [] => .tip
  | u::L => Rails.fixUp (Apex.rows g) (Apex.marks g R) (mask g (u::L)) (pins g (u::L))
    (starts g u) a b (h+1) (ledger g R a b h L)

theorem invariant (p : 0 < R) (a b h : Nat) (t : Valid g L) :
    Rails.Correct (Apex.rows g) (Apex.marks g R) (mask g L) (pins g L) a b (h+1)
      (batch g R h) (ledger g R a b h L) ∧
    Rails.Retains (Apex.rows g) (Apex.marks g R) h (pins g L) (ledger g R a b h L) := by
  induction L with
  | nil => exact ⟨Rails.origin _ _ _ _ _ _,Rails.Retains.blank _ _ _ _⟩
  | cons u L ih =>
    obtain ⟨d,e⟩ := ih t.tail
    have q := ready g p
    have k := changed p t
    rw [ledger]
    exact ⟨d.advance q k,(e.more k.sub).extend q k.ports (Nat.le_refl _) _ _ _⟩

def queryGraph (g : Source) (R a b h : Nat) (L : List Cmd) :=
  graph g L R a b h (batch g R h) (ledger g R a b h L) ++ placed g L

def result (g : Source) (R a b h : Nat) (u : Cmd) (L : List Cmd) :=
  Wave.reach (queryGraph g R a b h (u::L)) (node g u.2.1) (node g u.2.2)

theorem result_exact (p : 0 < R) (s : 6 ≤ a) (b h : Nat)
    (t : Valid g (u::L)) (k : u.1 = 3) :
    result g R a b h u L = Wave.reach (replay g.raw L) u.2.1 u.2.2 := by
  have q := (invariant p a b h t).1
  have e : Wave.arc (replay g.raw L) = target g.raw L :=
    funext fun _ => funext fun _ => propext (replay_mem ..)
  apply Bool.eq_iff_iff.mpr
  rw [result,Wave.reach_spec,Wave.reach_spec,e,queryGraph]
  refine (pasted (fun _ _ => pointwise p s t q) ⟨u,.head _,.inl rfl⟩
    ⟨u,.head _,.inr rfl⟩).trans ?_
  rw [ignore_read k]

theorem read_correct {P : Nat → Nat} (j : Call P) (k : asking j)
    (p : 0 < R) (s : 6 ≤ a) (b h : Nat) :
    result j.start R a b h j.cmd j.journal = j.answer := by
  apply result_exact p s _ _ (typed j.start (j.op::j.log))
  change Word.tagOf j.op.kind = 3
  rw [show j.op.kind = .ask from k]; rfl

end
end Reach.Poll
