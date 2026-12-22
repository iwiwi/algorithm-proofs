module
public import Reach.Switch

@[expose] public section

/-! One arbitrary phase on a disconnected old snapshot, with
unbounded deletions, a bounded number of insertions and an entirely
independent map for a current component. -/
namespace Reach.Patch
open Flux Tape Thirds Cost
variable {V E : Type} {p : Ends V E} {S : PredV E} {w n : Nat}

structure Phase (p : Ends V E) (S : PredV E) (w : Nat)
    (initial : Live E) (next : Live E → Operation E → Live E) (inv : Live E → Prop) : Prop where
  init : inv initial
  start : initial.live = S
  none : initial.additions = 0
  valid : ∀ s, inv s → Managed p w s
  step : ∀ s o, inv s → inv (next s o) ∧ Change s o (next s o)

theorem Law.online (h : Law p w S) : ∃ s next inv, Phase p S w s next inv := by
  obtain ⟨test,⟨O,t⟩,v,d⟩ := h
  have r : Rule p w test := ⟨fun _ _ x => (v _ _ x).2,d⟩
  exact ⟨_,fun s o => Classical.choose (r.next s o),_,r.start t,rfl,rfl,fun _ x => r.spanning x,
    fun s o => Classical.choose_spec (r.next s o)⟩

def Service (p : Ends V E) (s : Live E) (n : Nat) :=
  ∀ {Y J B : Type} [DecidableEq Y] [DecidableEq J] [DecidableEq B]
      {q : Ends Y J} {d : Ends B J} {r : Dart J → Dart J}
      {U : List Y} {L : List J} {D : List B} {i : Y → V} {j : J → E},
    Piece p s q i j → Sphere q d L U D → Orders q d r → simpleEnds q →
    (∀ e, e ∈ L) → Cubic q L → U.length ≤ n →
    ∀ dir, Piece.ReadyAt q d r U L dir n

theorem phases [DecidableEq E] [Inhabited E] (h : Packing p n S) :
    ∃ s next inv, Phase p S (1+4*radius n) s next inv ∧
      ∀ z, inv z → z.additions ≤ radius n → Service p z n := by
  obtain ⟨s,next,inv,f⟩ := h.law.online
  refine ⟨s,next,inv,f,fun z r few => ?_⟩
  intro Y J B _ _ _ q d r' U L D i j a b c t l k u dir
  exact a.report (f.valid z r) b c t l k u (Nat.le_refl _) few dir

end Reach.Patch
