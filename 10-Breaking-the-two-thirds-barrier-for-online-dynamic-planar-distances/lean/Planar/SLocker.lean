module
public import Planar.SOneChild

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece Credit
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (x : a.R)
def vector := Trie.array (a.len u) (fun k => nat (a.price (a.sourceAt u k) (a.addr x)))
def explicit (x : a.R) := p x ∨ ¬a.covered u x
def field (x : a.R) := pair (Ctx.flag (p x)) (if a.explicit u p x then a.vector u x else nil)
def labels := a.d.rows.record (a.field u p)
def farms := Trie.array (a.len u) (fun k => a.d.farm p (a.sourceAt u k))
def locked := pair (a.coverData u) (pair (a.labels u p) (a.farms u p))
end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {x : ∀ i, (a i).R} {k : I → Nat}

/-- A column can be copied by a single pointer. -/
structure Columns (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  place : G.Station a u
  checks : G.Checks a p
  copy : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (a (f j)).R⦄,
    Access G H f → H.Slot (fun j => a (f j)) x → (∀ j, p (f j) (x j)) →
    H.Fast (fun j => (a (f j)).vector (u (f j)) (x j))

theorem Columns.pull (b : G.Columns a u p) (h : Access G H f) :
    H.Columns (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.place.pull h,b.checks.pull h,fun ⦃_ _ _ _⦄ f => b.copy (h.comp f)⟩

theorem Columns.read (b : G.Columns a u p) (m : G.Slot a x) (y : ∀ i, p i (x i))
    (v : G.Idx k) (l : ∀ i, k i < (a i).len (u i)) :
    G.Idx (fun i => (a i).price ((a i).sourceAt (u i) (k i)) ((a i).addr (x i))) :=
  ⟨((b.copy (x:=x) (Access.refl _) m y).get v).same (fun i => Trie.entry _ (l i)),
    b.place.area.atlas.ceiling.2.mono (fun _ => Shore.ceiling ..)⟩

theorem Columns.issue (b : G.Columns a u p) (g : G.Depot (fun i => (a i).d))
    (v : G.Idx k) (l : ∀ i, k i < (a i).len (u i)) :
    G.Issued (fun i => (a i).d) p (fun i => (a i).sourceAt (u i) (k i)) :=
  ⟨g,b.checks,fun ⦃_ _ _ x⦄ h m y => (b.pull h).read (x:=x) m y (v.pull h) (fun _ => l _)⟩

structure Labeled (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  guard : G.Guard a u
  rep : G.Fast (fun i => (a i).labels (u i) (p i))

theorem Labeled.pull (b : G.Labeled a u p) (h : Access G H f) :
    H.Labeled (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.guard.pull h,b.rep.pull h⟩

theorem Labeled.field (b : G.Labeled a u p) (m : G.Slot a x) :
    G.Fast (fun i => (a i).field (u i) (p i) (x i)) :=
  (b.rep.get m).same (fun i => (a i).d.rows.read _ _)

theorem Labeled.checks (b : G.Labeled a u p) : G.Checks a p :=
  fun ⦃_ _ _ x⦄ h m => ((b.pull h).field (x:=x) m).left

theorem Labeled.vector (b : G.Labeled a u p) (m : G.Slot a x)
    (e : ∀ i, (a i).explicit (u i) (p i) (x i)) :
    G.Fast (fun i => (a i).vector (u i) (x i)) := by
  refine (b.field m).right.same ?_
  intro i;simp only [Shore.field,ite_eq_left (e i)];rfl

theorem Labeled.columns (b : G.Labeled a u p) : G.Columns a u p :=
  ⟨b.guard.loc,b.checks,fun ⦃_ _ _ x⦄ h m y =>
    (b.pull h).vector (x:=x) m (fun i => .inl (y i))⟩

theorem Labeled.read (b : G.Labeled a u p) (m : G.Slot a x) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Idx (fun i => (a i).price ((a i).sourceAt (u i) (k i)) ((a i).addr (x i))) := by
  refine ⟨(b.guard.covered (x:=x) (Access.refl _) m).sides ?_ ?_,
    b.guard.area.atlas.ceiling.2.mono (fun _ => Shore.ceiling ..)⟩
  · let T := {i // (a i).covered (u i) (x i)}
    have h := Access.use G (Subtype.val : T → I)
    exact ((b.guard.pull h).price (x:=fun i : T => x i.val)
      (Idx.pull m h) (fun i => i.property)
      (v:=fun i : T => (a i.val).sourceAt (u i.val) (k i.val))
      (Idx.pull (b.guard.loc.sourceAt v l) h)
      (fun i => (a _).source_mem _ _ (l _))).1
  · let T := {i // ¬(a i).covered (u i) (x i)}
    have h := Access.use G (Subtype.val : T → I)
    have y := (b.pull h).vector (x:=fun i : T => x i.val) (Idx.pull m h)
      (fun i => .inr i.property)
    exact (y.get (v.pull h)).same (fun i => Trie.entry _ (l _))

structure Locked (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  place : G.Station a u
  rep : G.Fast (fun i => (a i).locked (u i) (p i))

theorem Locked.pull (b : G.Locked a u p) (h : Access G H f) :
    H.Locked (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.place.pull h,b.rep.pull h⟩

theorem Locked.labels (b : G.Locked a u p) : G.Labeled a u p :=
  ⟨⟨b.place,b.rep.left⟩,b.rep.right.left⟩
theorem Locked.farm (b : G.Locked a u p) (v : G.Idx k) (l : ∀ i, k i < (a i).len (u i)) :
    G.Fast (fun i => (a i).d.farm (p i) ((a i).sourceAt (u i) (k i))) :=
  (b.rep.right.right.get v).same (fun i => Trie.entry _ (l i))

end Ctx
end Planar.SCPU
