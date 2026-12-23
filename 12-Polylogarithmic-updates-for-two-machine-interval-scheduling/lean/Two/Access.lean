module

public import Two.ListCost

@[expose] public section

namespace Two.Machine

open Cell

variable {δ : Nat} {I J K : Type} {D : Context I} {E : Context J} {F : Context K}
  {f : J → I} {g : K → J}

/-- A change of parameters for which the old input remains accessible. -/
structure Access (E : Context J) (D : Context I) (f : J → I) where
  size : ∀ j, D.size (f j) = E.size j
  input : Fast 0 E (fun j => D.input (f j))

def Access.refl (D : Context I) : Access D D id := ⟨fun _ => rfl,Fast.input D⟩

def Access.pull (D : Context I) (f : J → I) : Access (D.pull f) D f :=
  ⟨fun _ => rfl,Fast.input _⟩

def Access.plus (D : Context I) (a : I → Cell) : Access (D.plus a) D id :=
  ⟨fun _ => rfl,(Fast.input D).plus a⟩

/-- Evaluate a fixed input once before the charged computation. -/
def Fast.freeze {m : I → Nat} {a b : I → Cell} (h : Fast δ D a)
    (k : ∀ {E : Context I}, Access E D id → Fast 0 E a → Work δ E m b) : Work δ D m b :=
  let u := k (Access.plus D a) (Fast.last D a)
  (h.weaken u.pos).bind u

def Access.item {α : Type} (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) : Access (foldEnv D xs rep acc) D Item.i :=
  ⟨fun _ => rfl,foldEnv.base ..⟩

def Access.loop (L : Loop D J) : Access L.ctx D L.root := ⟨fun _ => rfl,L.base⟩

def Work.atCtx {m : I → Nat} {a : I → Cell} (h : Work δ D m a) (e : Access E D f) :
    Work δ E (fun j => m (f j)) (fun j => a (f j)) :=
  h.reindex _ (e.input.raiseTo δ (Nat.zero_le _)) e.size

def Access.comp (e : Access E D f) (h : Access F E g) :
    Access F D (fun k => f (g k)) :=
  ⟨fun k => (e.size _).trans (h.size k),e.input.atCtx h⟩

theorem Poly.atCtx {u : I → Nat} (h : Poly D u) (e : Access E D f) :
    Poly E (fun j => u (f j)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun j => by rw [← e.size]; exact hk _⟩

theorem Short.atCtx {u : I → Int} (h : Short D u) (e : Access E D f) :
    Short E (fun j => u (f j)) := Poly.atCtx (u:=fun i => bits (u i)) h e

def Word.atCtx {u : I → Int} (h : Word δ D u) (e : Access E D f) :
    Word δ E (fun j => u (f j)) := ⟨h.read.atCtx e,h.small.atCtx e⟩

def Test.atCtx {p : I → Prop} (h : Test δ D p) (e : Access E D f) :
    Test δ E (fun j => p (f j)) := by
  obtain ⟨_,r,h₁,h₂⟩ := h
  exact ⟨_,r.atCtx e,fun _ => h₁ _,fun _ => h₂ _⟩

def Test.choose {a : I → Cell} {m : I → Nat} {p : I → Prop} (h : Test δ D p)
    (yes : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      (∀ j, p (f j)) → Work δ E (fun j => m (f j)) (fun j => a (f j)))
    (no : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      (∀ j, ¬p (f j)) → Work δ E (fun j => m (f j)) (fun j => a (f j))) : Work δ D m a :=
  h.branch (yes (Access.pull _ _) (fun i => i.property))
    (no (Access.pull _ _) (fun i => i.property))

def Test.casesWord {u : I → Int} {p : I → Prop} (h : Test δ D p)
    (yes : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      (∀ j, p (f j)) → Word δ E (fun j => u (f j)))
    (no : ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
      (∀ j, ¬p (f j)) → Word δ E (fun j => u (f j))) : Word δ D u := by
  have a := yes (Access.pull D (@Subtype.val I p)) (fun i => i.property)
  have b := no (Access.pull D (@Subtype.val I (fun i => ¬p i))) (fun i => i.property)
  refine ⟨h.branch a.read b.read,?_⟩
  obtain ⟨k,hk⟩ := a.small
  obtain ⟨l,hl⟩ := b.small
  refine ⟨k+l,fun i => ?_⟩
  by_cases e : p i
  · exact Nat.le_trans (hk ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.le_add_right k l))
  · exact Nat.le_trans (hl ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.le_add_left l k))

/-- A scalar evaluation on any available input. -/
def Query (δ : Nat) (D : Context I) (u : I → Int → Int) :=
  ∀ {J : Type} {E : Context J} {f : J → I}, Access E D f →
    ∀ {x : J → Int}, Word δ E x → Word δ E (fun j => u (f j) (x j))

def Query.atCtx {u : I → Int → Int} (h : Query δ D u) (e : Access E D f) :
    Query δ E (fun j => u (f j)) :=
  fun a => h (e.comp a)

def Query.direct {u : I → Int → Int} {x : I → Int}
    (h : Query δ D u) (q : Word δ D x) : Word δ D (fun i => u i (x i)) :=
  h (Access.refl _) q

/-- Evaluate an argument once. The continuation may use a smaller
degree when it reads that argument by a projection. -/
def Word.bind {ε : Nat} {x y : I → Int} (w : Word δ D x) (_p : ε ≤ δ)
    (k : Word ε (D.plus (fun i => num (x i))) x →
      Word δ (D.plus (fun i => num (x i))) y) : Word δ D y := by
  have out := k ⟨Fast.last _ _,w.small⟩
  exact ⟨w.read.bind out.read,out.small⟩

def Query.raiseTo {u : I → Int → Int} (h : Query δ D u)
    (j : Nat) (le : δ ≤ j := by decide) : Query j D u := by
  intro J E f e x w
  apply w.bind le
  intro y
  exact (h (e.comp (Access.plus E _)) y).raiseTo j le

def Query.next {u : I → Int → Int} (h : Query δ D u) : Query (δ+1) D u :=
  h.raiseTo _ (Nat.le_succ δ)

def Word.next {u : I → Int} (a : Word δ D u) : Word (δ+1) D u :=
  a.raiseTo _ (Nat.le_succ δ)

def Query.min {u v : I → Int → Int} (h : Query δ D u) (g : Query δ D v) :
    Query δ D (fun i x => min (u i x) (v i x)) :=
  fun a _ w => (h a w).min (g a w)

def Query.thenQ {u v : I → Int → Int} (h : Query δ D u) (g : Query δ D v) :
    Query δ D (fun i x => v i (u i x)) :=
  fun a _ w => g a (h a w)

end Two.Machine
