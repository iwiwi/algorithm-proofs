module
public import Reach.ReadCycles

@[expose] public section

/-! Factoring the computed names through the abstract classes of a permutation. -/
namespace Reach.RingCode
open Flux Tape Alg
variable {X Y V E F : Type} {A B : List X} {s : X → X} {j : X → Nat}
  {x y : X} {u v i : Nat} {T : Tree Nat} {G : Wave.Arcs} {M : List Nat}

structure Acts (s : X → X) (j : X → Nat) (G : Wave.Arcs) (M : List Nat) : Prop where
  inj : Inject j
  ids : ∀ i, i ∈ M ↔ ∃ x, j x = i
  steps : ∀ i k, Wave.arc G i k ↔ ∃ x, j x = i ∧ j (s x) = k

structure Classes (s : X → X) (f : X → Y) : Prop where
  fixed : ∀ x, f (s x) = f x
  total : ∀ y, ∃ x, f x = y
  reach : ∀ x y, f x = f y → Path (Step s) x y

variable {f : X → Y}
namespace Acts
variable (g : Acts s j G M)
include g

theorem listed (x : X) : j x ∈ M := (g.ids _).mpr ⟨x,rfl⟩

theorem encode (p : Path (Step s) x y) : Path (Wave.arc G) (j x) (j y) := by
  apply p.map
  intro a b e
  exact Path.edge ((g.steps _ _).mpr ⟨a,rfl,congrArg j e⟩)

theorem lift (p : Path (Wave.arc G) (j x) i) : ∃ y, Path (Step s) x y ∧ j y = i := by
  induction p with
  | nil => exact ⟨x,.nil,rfl⟩
  | step _ h ih =>
    obtain ⟨y,q,e⟩ := ih
    obtain ⟨z,l,r⟩ := (g.steps _ _).mp h
    rw [←g.inj (l.trans e.symm)] at q
    exact ⟨s z,q.step rfl,r⟩

theorem represented (x : X) :
    ∃ y, j y = DF.owner (trace G M) (j x) ∧ Path (Step s) y x := by
  obtain ⟨m,p⟩ := trace_member (G:=G) (g.listed x)
  obtain ⟨y,l⟩ := (g.ids _).mp m
  rw [←l] at p
  obtain ⟨z,t,w⟩ := g.lift p
  exact ⟨y,l,g.inj w ▸ t⟩

omit g in
theorem fixed_path (c : Classes s f) (p : Path (Step s) x y) : f x = f y := by
  induction p with
  | nil => rfl
  | step _ e ih => exact ih.trans ((c.fixed _).symm.trans (congrArg f e))

theorem reflects (c : Classes s f) (x y : X) :
    DF.owner (trace G M) (j x) = DF.owner (trace G M) (j y) ↔ f x = f y := by
  constructor
  · intro k
    obtain ⟨a,h,p⟩ := g.represented x
    obtain ⟨b,d,q⟩ := g.represented y
    rw [←fixed_path c p,←fixed_path c q,g.inj (h.trans (k.trans d.symm))]
  intro e
  exact trace_eq (g.listed x) (g.encode (c.reach x y e)) (g.encode (c.reach y x e.symm))

theorem names (c : Classes s f) :
    ∃ v : Y → Nat, Inject v ∧ ∀ x, DF.owner (trace G M) (j x) = v (f x) := by
  let a y := Classical.choose (c.total y)
  have d (y) : f (a y) = y := Classical.choose_spec (c.total y)
  refine ⟨fun y => DF.owner (trace G M) (j (a y)),?_,?_⟩
  · intro i k e
    exact (d i).symm.trans (((g.reflects c _ _).mp e).trans (d k))
  exact fun x => (g.reflects c _ _).mpr (d _).symm

end Acts

end Reach.RingCode
