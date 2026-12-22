module
public import Reach.HistoryEdges

@[expose] public section

/-! Composing the nonreflexive parts of terminal relations. The intermediate vertices may differ between the two pieces. -/
namespace Reach.Snapshot
open Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def signature (G : Graph n) (P : PredV (Fin n)) : Graph n :=
  fun u v => u ≠ v ∧ P u ∧ P v ∧ Path G u v

variable {A B : Bool → PredV (Fin n)} {P Q : PredV (Fin n)}

def closedOn (G : Graph n) (P : PredV (Fin n)) := ∀ ⦃x y⦄, G x y → P x ∧ P y

theorem closedOn.ends (s : closedOn G P) (h : Path G x y) (n : x ≠ y) :
    P x ∧ P y := by
  induction h with
  | nil => exact (n rfl).elim
  | @step a b _ e ih =>
    by_cases m : x=a
    · subst a; exact s e
    exact ⟨(ih m).1,(s e).2⟩

theorem shrink_signature (s : closedOn G P) (h : ∀ v, P v → (A false v ↔ A true v)) :
    signature G (A false) = signature G (A true) := by
  funext x y; apply propext
  by_cases e : x ≠ y ∧ Path G x y
  · have k := s.ends e.2 e.1
    simp only [signature,h _ k.1,h _ k.2]
  unfold signature; grind

theorem join_pair (F : Bool → Graph n) : join F = add (F false) (F true) := by
  funext x y; apply propext
  exact ⟨fun ⟨i,e⟩ => by cases i; exact .inl e; exact .inr e,
    fun e => e.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

def mux {α : Type} (x y : α) : Bool → α := fun i => if i then y else x

theorem compress_pair {F : Bool → Graph n}
    (s : ∀ i, closedOn (F i) (A i))
    (sep : ∀ i v, A i v → A (!i) v → B i v)
    (inherited : ∀ i v, A i v → P v → B i v)
    (neighbor : ∀ i v, A i v → B (!i) v → B i v)
    (u : P x) (v : P y) :
    Path (join F) x y ↔ Path (join (fun i => signature (F i) (B i))) x y := by
  let T : PredV (Fin n) := fun t => P t ∨ ∃ i, B i t
  have a (i) (x) (t : A i x) (q : T x) : B i x := by
    rcases q with p|⟨j,p⟩
    · exact inherited _ _ t p
    by_cases e : j=i
    · exact e ▸ p
    exact neighbor i x t ((show j=(!i) by cases i <;> cases j <;> simp_all) ▸ p)
  have c : Cover F A T := by
    refine ⟨fun i _ _ t => s i t,?_⟩
    intro i j x f g
    by_cases h : i=j
    · exact .inl h
    have e : j=(!i) := by cases i <;> cases j <;> simp_all
    exact .inr (.inr ⟨i,sep _ _ f (e ▸ g)⟩)
  constructor
  · intro p
    apply ((c.compress (.inl u) (.inl v)).mp p).expand
    rintro w z ⟨i,b,k,h⟩
    by_cases n : w=z
    · subst z; exact .nil
    have m := (s i).ends h n
    exact .edge ⟨i,n,a i w m.1 b,a i z m.2 k,h⟩
  intro p; apply p.expand
  rintro _ _ ⟨i,_,_,_,h⟩
  exact h.expand (fun _ _ e => .edge ⟨i,e⟩)

end Reach.Snapshot
