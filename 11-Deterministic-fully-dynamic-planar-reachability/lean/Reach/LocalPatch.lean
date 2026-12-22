module
public import Reach.Retain

@[expose] public section

/-! Patch data local to each clean vertex. The turn bit is locally
constant along old edges avoiding all dirty endpoints. This includes
marking a cut of the rim even when its unordered edge survives. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

variable {M : E → Rel Nat} {N : J → Rel Nat} {D : PredV Nat} {turn : Signal Nat}

structure StarChange (p : Ends Nat E) (q : Ends Nat J)
    (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : E → Rel Nat) (N : J → Rel Nat) (u : E → J) (v : Nat) (b : Bool) : Prop where
  ends : ∀ e, meets p e v → q (u e) = p e
  bits : ∀ e, meets p e v → N (u e) = M e
  inj : ∀ e f, meets p e v → meets p f v → u e = u f → e = f
  onto : ∀ f, meets q f v → ∃ e, meets p e v ∧ u e = f
  same : b = false → ∀ x, site p x = v → s (carry u x) = carry u (r x)
  reverse : b = true → ∀ x, site p x = v → s (carry u (r x)) = carry u x

structure LocalPatch (p : Ends Nat E) (q : Ends Nat J)
    (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : E → Rel Nat) (N : J → Rel Nat) (u : E → J) (D : PredV Nat) (turn : Signal Nat) :
    Prop where
  clean : ∀ v, ¬D v → StarChange p q r s M N u v (turn v)
  uniform : ∀ e, ¬D (p e).1 → ¬D (p e).2 → turn (p e).1 = turn (p e).2

def freeOf (a : Signal Nat) (D : PredV Nat) := ∀ v, a v = true → ¬D v

theorem present_iff (R : Panel p d r L) (e : E) :
    R.touch e ↔ ∃ v, R.openSet v ∧ meets p e v := by
  constructor
  · rintro ⟨b,l⟩
    exact ⟨_,l,by cases b; exact .inl rfl; exact .inr rfl⟩
  · rintro ⟨_,l,h|h⟩
    · subst_vars; exact ⟨false,l⟩
    · subst_vars; exact ⟨true,l⟩

namespace LocalPatch
variable (z : LocalPatch p q r s M N u D turn) (off : freeOf R.area D)
include z off

theorem across {x y : Nat} (path : Path (whole p R.edges) x y) : turn x = turn y := by
  induction path with
  | nil => rfl
  | step _ e ih =>
    obtain ⟨f,v,j⟩ := e
    obtain ⟨l,h⟩ := (R.edgeEnds _).mp (List.mem_filter.mp v).2
    have same := z.uniform _ (off _ l) (off _ h)
    apply ih.trans
    rcases j with a|a <;> rw [a] at same
    · exact same
    · exact same.symm

theorem fixed (v : Nat) (h : R.openSet v) :
    StarChange p q r s M N u v (turn R.key) := by
  have e := z.across off (x := v) (y := R.key) (R.page.region.connected _ _ h R.key_inside)
  rw [← e]; exact z.clean _ (off _ h)

theorem transfer (e : E) (h : R.touch e) : q (u e) = p e ∧ N (u e) = M e := by
  obtain ⟨v,m,k⟩ := (present_iff _ _).mp h
  exact ⟨(z.fixed off v m).ends e k,(z.fixed off v m).bits e k⟩

theorem mirror (eq : S.area = R.area) : Mirror R S u (turn R.key) := by
  refine ⟨eq,fun e h => (z.transfer off e h).1,?_,?_,?_,?_⟩
  · intro e f l h k
    have same := (z.transfer off f h).1.symm.trans
      ((congrArg q k.symm).trans (z.transfer off _ l).1)
    obtain ⟨v,a,b⟩ := (present_iff _ _).mp l
    exact (z.fixed off _ a).inj _ _ b (by rw [meets,same]; exact b) k
  · intro f h
    obtain ⟨v,a,b⟩ := (present_iff _ _).mp h
    rw [Panel.openSet,eq] at a
    obtain ⟨e,k,g⟩ := (z.fixed off _ a).onto _ b
    exact ⟨e,(present_iff _ _).mpr ⟨_,a,k⟩,g⟩
  · exact fun t x m => (z.fixed off (site p x) m).same t x rfl
  · exact fun t x m => (z.fixed off (site p x) m).reverse t x rfl

theorem bits (e : E) (on : R.keep e = true) : N (u e) = M e :=
  (z.transfer off e (Panel.present_kept on)).2

end LocalPatch
end Reach.Tape
