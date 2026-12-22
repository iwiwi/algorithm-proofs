module
public import Planar.SSplitter

@[expose] public section

namespace Planar.SCPU
open Target QCircuit QCircuit.Layout
variable {D F : Type} {f : D → D} {S : D → Prop} {x y : D}

theorem Reach.along : Reach (fun a b => f a = b) x y ↔ Along f x y := by
  refine ⟨fun h => h _ ?_ .refl,fun h => ?_⟩
  · rintro a b p rfl; exact .more p
  · induction h with
    | refl => exact .start
    | more _ ih => exact ih.more rfl

theorem Reach.skip : Reach (fun a b => ¬S a ∧ f a = b) x y ∧ S y ↔ Skip f S x y := by
  constructor
  · rintro ⟨h,m⟩
    have step : Skip f S y y → Skip f S x y :=
      h (fun z => Skip f S z y → Skip f S x y)
        (by rintro a b u ⟨n,rfl⟩ g;exact u (.pass n g)) id
    exact step (.hit m)
  · intro h
    refine ⟨?_,h.kept⟩
    induction h with
    | hit => exact .start
    | pass no _ ih => exact fun P g p => ih P g (g _ _ p ⟨no,rfl⟩)

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
  {A B : I → Type} {d : ∀ i, Dict (A i)} {p : ∀ i, A i → Prop}
  {g : ∀ i, A i → A i} {x y : ∀ i, A i}

def Follow (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) (g : ∀ i, A i → A i) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, A (f j)⦄, Access G H f →
    H.Idx (fun j => (d (f j)).key (x j)) → H.Idx (fun j => (d (f j)).key (g (f j) (x j)))

theorem Follow.pull (u : G.Follow d g) (h : Access G H r) :
    H.Follow (A:=fun j => A (r j)) (fun j => d (r j)) (fun j => g (r j)) :=
  fun ⦃_ _ _ _⦄ a => u (h.comp a)

theorem Follow.orbit (u : G.Follow d g) (a : G.Enum d)
    {v : ∀ i, A i → B i} (o : ∀ i, Orbits (g i) (v i)) :
    G.Adj d (fun i x y => v i x = v i y) := by
  have t : G.Adj d (fun i x y => g i x = y) :=
    fun ⦃_ _ _ _ _⦄ h m n => (a.pull h).eq (u h m) n
  intro J H f x y h m n
  exact ((t.pull h).reach (a.pull h) m n).same
    (fun j => Reach.along.trans ((o (f j)).iff _ _).symm)

theorem Follow.skip (u : G.Follow d g) (a : G.Enum d) (s : G.Inspect d p)
    (h : ∀ i, Skip (g i) (p i) (x i) (y i)) (m : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => (d i).key (y i)) := by
  have t : G.Adj d (fun i x y => ¬p i x ∧ g i x = y) :=
    fun ⦃_ _ _ _ _⦄ h m n => (s h m).neg.and ((a.pull h).eq (u h m) n)
  apply a.one (fun i => Skip (g i) (p i) (x i)) y h (fun i _ q => q.unique (h i))
  exact (((t.pull a.access).reach (a.pull a.access) (m.pull a.access) a.idx).and
    (s.each a)).same (fun _ => Reach.skip)

theorem Follow.jump (u : G.Follow d g) (a : G.Enum d) (s : G.Inspect d p)
    {v : ∀ i, A i → B i} (o : ∀ i, Orbits (g i) (v i)) :
    G.Follow (fun i => (d i).restrict (p i)) (fun i => (o i).jump (p i)) := by
  intro J H f x h m
  exact (u.pull h).skip (a.pull h) (s.pull h)
    (fun j => (o (f j)).advance (p (f j)) (x j)) (u (x:=fun j => (x j).val) h m)

end Ctx
end Planar.SCPU
