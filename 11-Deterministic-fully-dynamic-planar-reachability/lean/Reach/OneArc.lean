module
public import Reach.Insertion

@[expose] public section

/-! The old rotation is obtained by skipping the new edge. Each
interrupted old successor is charged to a different new dart. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

structure OneArc (f : Frame V F E) (q : Frame Y K J) (M : Signal (Dart E))
    (N : Signal (Dart J)) (a : Dart E → Nat) (b : Dart J → Nat) (u : Dart E → Dart J)
    (e : J) : Prop where
  labels : ∀ x, a x = b (u x)
  mate : ∀ x, u (twin x) = twin (u x)
  flags : ∀ x, M x = N (u x)
  after : ∀ x, q.r (u x) = u (f.r x) ∨ (q.r (u x)).1 = e

variable {u : Dart E → Dart J} {e : J}

theorem OneArc.patches (h : OneArc f q M N a b u e) (i : Inject a) (j : Inject b) :
    ∃ D, Budget D 6 ∧ (∀ z, z.1 = e → D (b z)) ∧
      Edit f.ends q.ends f.rot q.rot (f.dir M) (q.dir N) a b D (fun _ => false) ∧
      Edit q.ends f.ends q.rot f.rot (q.dir N) (f.dir M) b a D (fun _ => false) := by
  let g := q.r ∘ u
  have inj : Inject g := by
    intro x y l
    exact i ((h.labels x).trans ((congrArg b (q.order.perm l)).trans (h.labels y).symm))
  have tiny : Budget (fun z : Dart J => z.1 = e) 2 := by
    refine ⟨[(e,false),(e,true)],Nat.le_refl _,?_⟩
    rintro ⟨a,c⟩ t
    change a = e at t; subst a; cases c <;> simp
  have count : Budget (fun x => (q.r (u x)).1 = e) 2 :=
    Patch.pull inj tiny (fun _ z => z)
  exact single_support i j ⟨h.labels,h.mate,h.flags,fun x l => (h.after x).resolve_right l⟩ count e

theorem OneArc.within {L : List E} {A : List J} (h : OneArc f q M N a b u e)
    (i : Inject a) (j : Inject b) (simple : Simple q.p)
    (left : L.Nodup) (right : A.Nodup) (coversL : ∀ x, x ∈ L) (coversA : ∀ x, x ∈ A)
    (same : ∀ y, y.1 ≠ e → ∃ x, u x = y) :
    Budget (exits f.ends q.ends a b (f.dir M) (q.dir N)) 18 ∧
    Budget (exits q.ends f.ends b a (q.dir N) (f.dir M)) 18 := by
  obtain ⟨D,g,v,z,_⟩ := h.patches i j
  classical
  apply z.count i j (q.simple simple) (f.cubic left) (q.cubic right)
    (f.labels_all coversL) (q.labels_all coversA) (fun x _ => ⟨_,h.labels _⟩) _ g
  intro y clean
  obtain ⟨x,rfl⟩ := same y (fun c => clean (v y c))
  exact ⟨_,h.labels x⟩

end Reach.Ports
