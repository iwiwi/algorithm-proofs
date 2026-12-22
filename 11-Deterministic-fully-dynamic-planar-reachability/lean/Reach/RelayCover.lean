module
public import Reach.PromoRun

@[expose] public section

/-! Replacement by exact terminal relations in a disjoint family, allowing empty and singleton parts. -/
namespace Reach.Relay
open Alg Sweeps Signs Contours Promote Flux Tape
variable {X E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {A : X → Signal Nat} {D : PredV (Dart E)}
  {T U : PredV Nat} {G C Z : Rel Nat} {K : X → Rel Nat} {H : X → PredV Nat}
  {l : List Arc} {x y i j : Nat} {B : List Nat} {W : Mesh} {M : Hub.Wiring}

def near (G : Rel Nat) (T : PredV Nat) := ∀ x y, G x y → T x ∧ T y

def parts (C : Rel Nat) (K : X → Rel Nat) : Option X → Rel Nat
  | none => C
  | some i => K i

theorem joined (C : Rel Nat) (K : X → Rel Nat) :
    join (parts C K) = add C (join K) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_|i,e⟩
    · exact .inl e
    exact .inr ⟨i,e⟩
  rintro (e|⟨i,e⟩)
  · exact ⟨none,e⟩
  exact ⟨some i,e⟩

theorem scope (h : near G T) (m : Path G x y) : x=y ∨ (T x ∧ T y) := by
  induction m with
  | nil => exact .inl rfl
  | step _ z ih =>
    obtain ⟨u,v⟩ := h _ _ z
    exact .inr ⟨ih.elim (fun e => e.symm ▸ u) And.left,v⟩

theorem ordinary (e : near C U) (h : ∀ i, near (K i) (Weld.openSet (A i)))
    (d : ∀ i j x, A i x = true → A j x = true → i=j)
    (z : ∀ i x, A i x = true → U x → H i x) (s : U x) (t : U y) :
    Path (add C (join K)) x y ↔
      Path (add C (join (fun i => clip (K i) (H i)))) x y := by
  have c : Cover (parts C K) (Weld.zones U (fun i => Weld.openSet (A i))) U := by
    constructor
    · intro i; cases i
      · exact e
      exact h _
    intro i j x a b
    cases i
    · exact .inr a
    cases j
    · exact .inr b
    exact .inl (congrArg some (d _ _ _ a b))
  constructor
  · intro m
    rw [←joined] at m
    apply ((c.compress s t).mp m).expand
    rintro x y ⟨_|i,v,w,b⟩
    · exact b.expand (fun _ _ l => .edge (.inl l))
    rcases scope (h i) b with rfl|⟨l,r⟩
    · exact .nil
    exact .edge (.inr ⟨i,z i _ l v,z i _ r w,b⟩)
  intro m
  apply m.expand
  rintro x y (v|⟨i,_,_,w⟩)
  · exact .edge (.inl v)
  exact w.expand (fun _ _ l => .edge (.inr ⟨i,l⟩))

end Reach.Relay
