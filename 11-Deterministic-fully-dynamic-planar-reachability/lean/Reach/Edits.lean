module
public import Reach.Neighbor

@[expose] public section

/-! A patch between two components of the subcubic support. All
its tests are on vertex names and orders before subdivision. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

variable {D : PredV Nat} {g : Dart E → Nat} {h : Dart J → Nat} {t : Signal V}

def centers (D : PredV Nat) (z : Nat) := ∃ v, D v ∧ 4*v = z

theorem center (D : PredV Nat) (v : Nat) : centers D (4*v) ↔ D v := by
  constructor
  · rintro ⟨u,m,e⟩
    rwa [show v = u by omega]
  exact fun l => ⟨_,l,rfl⟩

theorem center_budget {d : Nat} (m : Budget D d) : Budget (centers D) d := by
  obtain ⟨l,k,n⟩ := m
  refine ⟨l.map (4*·),by simpa using k,?_⟩
  rintro z ⟨v,q,rfl⟩
  exact List.mem_map.mpr ⟨v,n _ q,rfl⟩

structure Edit (p : Ends V E) (q : Ends Y J) (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (a : V → Nat) (b : Y → Nat)
    (D : PredV Nat) (t : Signal V) : Prop where
  edges : parallel p (D ∘ a) t
  compare : ∀ v w, a v = b w → ¬D (a v) → Compare p q r s M N a b v w (t v)

theorem Edit.transport (e : Edit p q r s M N a b D t) (f : Signal E) (l : Signal J) :
    Edit (rev p f) (rev q l) (reord r f) (reord s l) (flags M f) (flags N l) a b D t := by
  refine ⟨?_,fun v w u h => (e.compare v w u h).transport _ _⟩
  intro x
  unfold rev
  split
  · exact fun m n => (e.edges _ n m).symm
  exact e.edges x

theorem Edit.coincident (e : Edit p q r s M N a b D t) (i : Inject b)
    (sp : sorted p a) (sq : sorted q b)
    (z : Assigned p g) (y : Assigned q h) {u : E → J}
    (names : Renames p q a b u) (stable : respects p q a b g h) :
    parallel p (centers D ∘ tag (point p a g)) t ∧
    coincides p q r s M N (point p a g) (point q b h) u (centers D ∘ tag (point p a g)) t
      (VertexTree.labels q (point q b h) ones) := by
  have eq : centers D ∘ tag (point p a g) = D ∘ a :=
    funext (fun v => propext (center D _))
  rw [eq]
  refine ⟨e.edges,?_⟩
  intro v m n
  obtain ⟨w,l⟩ := common z y n
  exact ⟨w,(e.compare v w l m).aligned i sp sq names stable⟩

theorem has_dart {L : List E} (full : Full p L) (root : Nonempty E) (v : V) :
    ∃ x, site p x = v := by
  obtain ⟨e⟩ := root
  have l := full (p e).1 v
  cases l with
  | nil => exact ⟨(e,false),rfl⟩
  | step _ u =>
    obtain ⟨b,_,m⟩ := u
    obtain ⟨_,_,_,t⟩ := as_slot m
    exact ⟨_,t⟩

theorem Edit.rename (e : Edit p q r s M N a b D t) (i : Inject b) (sm : Ports.Simple q)
    {L : List E} (full : Full p L) :
    (∀ v w, a v = b w → D (a v)) ∨ ∃ u, Renames p q a b u := by
  by_cases all : ∀ v w, a v = b w → D (a v)
  · exact .inl all
  right
  by_cases old : Nonempty E
  · obtain ⟨v,u⟩ := Classical.not_forall.mp all
    obtain ⟨w,n⟩ := Classical.not_forall.mp u
    obtain ⟨h,l⟩ := Classical.not_imp.mp n
    obtain ⟨x,m⟩ := has_dart full old v
    obtain ⟨y,_⟩ := (e.compare v w h l).around _ m
    exact exists_rename i sm ⟨y.1⟩ _ _
  exact ⟨fun x => False.elim (old ⟨x⟩),fun x => False.elim (old ⟨x⟩)⟩

end Reach.Naming
