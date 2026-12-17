module

public import Sorting.Round

@[expose] public section

/-!
# Composing deterministic comparison strategies

An oracle is only used to state the semantics. Subtrees may depend on
the earlier result and its path length, both known to the algorithm.
-/

namespace Sorting
variable {Ω Q A B : Type}

namespace Tree

def annotate : Tree Q A → Tree Q (A × ℕ)
  | .leaf a => .leaf (a,0)
  | .ask q l r =>
    .ask q (l.annotate.bind (fun p => .leaf (p.1,p.2+1)))
           (r.annotate.bind (fun p => .leaf (p.1,p.2+1)))

@[simp] theorem run_annotate (t : Tree Q A) (f : Q → Bool) :
    t.annotate.run f = (t.run f,t.depth f) := by
  induction t with
  | leaf => rfl
  | ask q l r hl hr =>
    simp only [annotate,run,run_bind,hl,hr,depth]
    split <;> rfl

@[simp] theorem depth_annotate (t : Tree Q A) (f : Q → Bool) :
    t.annotate.depth f = t.depth f := by
  induction t with
  | leaf => rfl
  | ask q l r hl hr =>
    simp only [annotate,depth,depth_bind,hl,hr,add_zero]
end Tree

def Game (f : Ω → Q → Bool) (P : Ω → Prop) (post : Ω → A → ℕ → Prop) : Prop :=
  ∃ t : Tree Q A, ∀ ω, P ω → post ω (t.run (f ω)) (t.depth (f ω))

namespace Game
variable {f : Ω → Q → Bool} {P P' : Ω → Prop} {R R' : Ω → A → ℕ → Prop}
  {S : Ω → B → ℕ → Prop}

theorem done (a : A) (h : ∀ ω, P ω → R ω a 0) : Game f P R := ⟨.leaf a,h⟩

theorem mono (g : Game f P R) (hp : ∀ ω, P' ω → P ω)
    (hr : ∀ ω, P' ω → ∀ a d, R ω a d → R' ω a d) : Game f P' R' := by
  obtain ⟨t,ht⟩ := g
  exact ⟨t,fun ω h => hr ω h _ _ (ht ω (hp _ h))⟩

theorem ret (g : Game f P R) (b : A → ℕ → B)
    (h : ∀ ω, P ω → ∀ a d, R ω a d → S ω (b a d) d) : Game f P S := by
  obtain ⟨t,ht⟩ := g
  refine ⟨t.annotate.bind (fun y => .leaf (b y.1 y.2)),fun ω hω => ?_⟩
  simp only [Tree.run_bind,Tree.depth_bind,Tree.depth_annotate,Tree.run_annotate,
    Tree.run,Tree.depth,add_zero]
  exact h ω hω _ _ (ht ω hω)

theorem ask (q : Q)
    (l : Game f (fun ω => P ω ∧ f ω q = true) (fun ω a d => R ω a (d+1)))
    (r : Game f (fun ω => P ω ∧ f ω q = false) (fun ω a d => R ω a (d+1))) :
    Game f P R := by
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  refine ⟨.ask q u v,fun ω h => ?_⟩
  cases he : f ω q with
  | false => simpa only [Tree.run,Tree.depth,he,Bool.false_eq_true,ite_false] using hv ω ⟨h,he⟩
  | true => simpa only [Tree.run,Tree.depth,he,ite_true] using hu ω ⟨h,he⟩

theorem bind (g : Game f P R)
    (k : ∀ (a : A) (d : ℕ), Game f (fun ω => P ω ∧ R ω a d)
      (fun ω b e => S ω b (d+e))) : Game f P S := by
  obtain ⟨t,ht⟩ := g
  unfold Game at k
  choose u hu using k
  refine ⟨t.annotate.bind (fun y => u y.1 y.2),fun ω hω => ?_⟩
  rw [Tree.run_bind,Tree.depth_bind,Tree.depth_annotate,Tree.run_annotate]
  exact hu _ _ ω ⟨hω,ht ω hω⟩

theorem vacuous [Nonempty A] (h : ¬∃ ω, P ω) : Game f P R :=
  done (Classical.arbitrary _) fun ω hω => (h ⟨ω,hω⟩).elim
end Game

/-- A cut may be implemented in either orientation. On equality either
branch is allowed, and reversal is available by negation. -/
def Cuts (f : Ω → Q → Bool) (P : Ω → Prop) (x : Ω → ℝ) : Prop :=
  ∀ (t : ℝ), ∃ q : Q, ∃ flip : Bool, ∀ ω, P ω →
    (f ω q = flip → t ≤ x ω) ∧ (f ω q ≠ flip → x ω ≤ t)

namespace Cuts
variable {f : Ω → Q → Bool} {P P' : Ω → Prop} {x : Ω → ℝ}
  {R : Ω → A → ℕ → Prop}

theorem restrict (c : Cuts f P x) (hp : ∀ ω, P' ω → P ω) : Cuts f P' x := by
  intro t
  obtain ⟨q,b,h⟩ := c t
  exact ⟨q,b,fun ω hω => h ω (hp _ hω)⟩

theorem neg (c : Cuts f P x) : Cuts f P (fun ω => -x ω) := by
  intro t
  obtain ⟨q,b,h⟩ := c (-t)
  refine ⟨q,!b, fun ω hω => ?_⟩
  obtain ⟨h₁,h₂⟩ := h ω hω
  constructor
  · intro he
    have : f ω q ≠ b := by rw [he];simp
    exact le_neg.mpr (h₂ this)
  · intro he
    have : f ω q = b := by cases b <;> cases hh : f ω q <;> simp_all
    exact neg_le.mpr (h₁ this)

theorem test (c : Cuts f P x) (t : ℝ)
    (u : Game f (fun ω => P ω ∧ t ≤ x ω) (fun ω a d => R ω a (d+1)))
    (l : Game f (fun ω => P ω ∧ x ω ≤ t) (fun ω a d => R ω a (d+1))) :
    Game f P R := by
  obtain ⟨q,b,hq⟩ := c t
  apply Game.ask q
  · cases b
    · exact l.mono (fun ω h => ⟨h.1,(hq ω h.1).2 (by rw [h.2];decide)⟩) (fun _ _ _ _ h => h)
    · exact u.mono (fun ω h => ⟨h.1,(hq ω h.1).1 h.2⟩) (fun _ _ _ _ h => h)
  · cases b
    · exact u.mono (fun ω h => ⟨h.1,(hq ω h.1).1 h.2⟩) (fun _ _ _ _ h => h)
    · exact l.mono (fun ω h => ⟨h.1,(hq ω h.1).2 (by rw [h.2];decide)⟩) (fun _ _ _ _ h => h)

theorem real (i : A) (P : (A → ℝ) → Prop) : Cuts realAnswer P (fun w => w i) := by
  intro t
  refine ⟨.cut i t,false,fun ω _ => ?_⟩
  simp [realAnswer]
  exact fun h => h.le
end Cuts
end Sorting
