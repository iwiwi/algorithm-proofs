module
public import Reach.Repaired

@[expose] public section

/-! Repair sources may belong to different old components. Neither
their physical edge types nor their face and rotation labels have to
agree. Only the clean common vertices of a component pair matter. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

variable {M : E → Rel Nat} {N : J → Rel Nat} {B W : Nat} {bank other : Cache}
    {turn : Signal Nat} {D : PredV Nat} {scope a f : Signal Nat}

def combined (bank other : Cache) : Cache := fun l z => bank l z ∨ other l z

def domains (bank : Cache) (a : Signal Nat) :=
  ∀ l, cached bank l → inside l.area a ∧ ∃ v, l.area v = true

def leavesApart (a f : Signal Nat) := ∀ v, a v = true → f v = true → False

theorem Archive.domains (h : Archive M B W R) : Tape.domains h.bank R.area :=
  fun _ m => ⟨h.covered m,h.nonzero m⟩

theorem cache_or {l : Layout} : cached (combined bank other) l ↔ cached bank l ∨ cached other l :=
  ⟨fun ⟨z,h⟩ => h.imp (fun m => ⟨z,m⟩) (fun m => ⟨z,m⟩),
    fun h => h.elim (fun ⟨z,m⟩ => ⟨z,.inl m⟩) (fun ⟨z,m⟩ => ⟨z,.inr m⟩)⟩

theorem different (l : domains bank a) (v : domains other f) (z : leavesApart a f)
    {x y : Layout} (h : cached bank x) (k : cached other y) : x.area ≠ y.area := by
  intro eq
  obtain ⟨u,m⟩ := (l _ h).2
  exact z u ((l _ h).1 u m) ((v _ k).1 u (eq ▸ m))

theorem combined_ok (l : domains bank a) (v : domains other f) (z : leavesApart a f)
    (x : Consistent bank) (y : Consistent other) : Consistent (combined bank other) := by
  constructor
  · intro m n h k eq
    rcases cache_or.mp h with b|b <;> rcases cache_or.mp k with c|c
    · exact x.single _ _ b c eq
    · exact (different l v z b c eq).elim
    · exact (different l v z c b eq.symm).elim
    · exact y.single _ _ b c eq
  · intro m n h i
    exact cache_or.mpr ((cache_or.mp h).imp (fun t => x.children _ _ t i)
      (fun t => y.children _ _ t i))

theorem combined_domains (l : domains bank a) (v : domains other f) :
    domains (combined bank other) (fun x => a x || f x) := by
  intro t m
  rcases cache_or.mp m with h|h
  · exact ⟨fun x k => Bool.or_eq_true_iff.mpr (.inl ((l _ h).1 x k)),(l _ h).2⟩
  · exact ⟨fun x k => Bool.or_eq_true_iff.mpr (.inr ((v _ h).1 x k)),(v _ h).2⟩

variable [DecidableEq J]

theorem combined_access (l : Accessible q c s A N B W bank D scope)
    (v : Accessible q c s A N B W other D scope) :
    Accessible q c s A N B W (combined bank other) D scope := by
  rintro P u z g h off (m|m)
  · exact l _ _ z g h off m
  · exact v _ _ z g h off m

def unavailable (a f : Signal Nat) (D : PredV Nat) :=
  fun v => D v ∨ a v ≠ true ∨ f v ≠ true

theorem Archive.unused (h : Archive M B W R)
    (z : ∀ x, R.openSet x → scope x = true → D x) :
    Accessible q c s A N B W h.bank D scope := by
  intro P l v _ t o hit
  obtain ⟨m,x,b⟩ := h.domains _ ⟨v,hit⟩
  exact (o _ b (z _ (m _ b) (t _ b))).elim

variable [DecidableEq E]

theorem Archive.local_access (h : Archive M B W R)
    (whole : ∃ t : List K, Universe t)
    (change : LocalPatch p q r s M N u (unavailable R.area scope D) turn) :
    Accessible q c s A N B W h.bank D scope := by
  intro P l v g t o hit
  obtain ⟨m,_⟩ := h.domains _ ⟨v,hit⟩
  obtain ⟨U,y,rfl,rfl⟩ := h.backup _ _ hit
  apply access_node whole U y g _ change
  exact fun x a b => b.elim (o x a)
    (fun e => e.elim (fun u => u (m x a)) (fun u => u (t x a)))

end Reach.Tape
