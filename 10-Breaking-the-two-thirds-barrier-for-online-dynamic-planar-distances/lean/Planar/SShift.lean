module
public import Planar.SPrecompute

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Profile}
    {k l r : I → Nat} {x y : ∀ i, (a i).A} {t : ∀ i, (a i).Offset}
    {nz : ∀ i, (a i).L ≠ []}

structure Shifted (G : Ctx I) (a : I → Profile) (t : ∀ i, (a i).Offset) : Prop where
  setup : G.Prepared a
  fits : ∀ i, (a i).fits (t i)
  shift : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (a (f j)).A⦄,
    Access G H f → Listed (fun j => a (f j)) x → H.PlaceID (fun j => a (f j)) x →
      H.Idx (fun j => t (f j) (x j))

theorem Shifted.pull (b : G.Shifted a t) (h : Access G H f) :
    H.Shifted (fun j => a (f j)) (fun j => t (f j)) :=
  ⟨b.setup.pull h,fun _ => b.fits _,fun ⦃_ _ _ _⦄ k => b.shift (h.comp k)⟩

theorem Shifted.basis (b : G.Shifted a t) : G.Basis a := b.setup.basis

theorem Shifted.cost (b : G.Shifted a t) (m : Listed a x) (u : G.PlaceID a x) (j : G.Idx k) :
    G.Idx (fun i => (a i).cost (t i) (k i) (x i)) :=
  (b.basis.atIndex m u j).add (b.shift (x:=x) (Access.refl _) m u)

theorem Shifted.gain (b : G.Shifted a t) (m : Listed a x) (u : G.PlaceID a x) (j : G.Idx k) :
    G.Idx (fun i => (a i).advantage (t i) (k i) (x i)) :=
  b.basis.cap.timesTwo.sub (b.cost m u j)

theorem Shifted.beats (b : G.Shifted a t) (m : Listed a x) (u : G.PlaceID a x)
    (w : Listed a y) (v : G.PlaceID a y) (lo : G.Idx l) (hi : G.Idx r) :
    G.Check (fun i => (a i).beats (t i) (x i) (y i) (l i) (r i)) := by
  have d := b.setup.pivot w v m u
  have z := hi.sub (Idx.const G 1)
  exact (Check.le (b.cost m u lo) (b.cost w v lo)).and
    ((Check.le (b.cost m u z) (b.cost w v z)).and
      ((Check.le lo d).imp ((Check.lt d hi).imp (Check.le (b.cost m u d) (b.cost w v d)))))

theorem Roster.head {A : I → Type} {e : ∀ i, A i → Nat} {L : ∀ i, List (A i)}
    (b : G.Roster e L) (h : ∀ i, L i ≠ []) :
    G.Idx (fun i => e i ((L i).head (h i))) := by
  refine ⟨b.list.left.same ?_,b.name.count _⟩
  intro i;dsimp only;generalize h i = p;generalize L i = l at *
  cases l with
  | nil => contradiction
  | cons => rfl

theorem Shifted.best (b : G.Shifted a t) (nz : ∀ i, (a i).L ≠ []) (z : G.Idx l) :
    G.Paid (fun i => nat ((a i).e ((a i).best (t i) (nz i) (l i)))) (fun i => (a i).b) := by
  let r := b.basis.sites
  have v := r.head nz
  have q := b.gain (x:=fun i => (a i).L.head (nz i)) (fun i => List.head_mem _) v z
  have h := r.access
  have w := (b.pull h).gain (x:=Item.x) (fun j => j.mem) r.code (z.pull h)
  exact r.winner (fun _ _ => True) (fun i => (a i).advantage (t i) (l i))
    (fun i => (a i).L.head (nz i)) v q (Check.const _ True) w
    ⟨_,b.basis.cap.timesTwo.2,fun _ _ => Nat.sub_le ..⟩

theorem Shifted.whole (b : G.Shifted a t) (nz : ∀ i, (a i).L ≠ [])
    (z : G.Idx l) (y : G.Idx r) :
    G.Paid (fun i => flag ((a i).whole (t i) (nz i) (l i) (r i))) (fun i => (a i).b) := by
  apply (b.best nz z).bind
  let win i := (a i).best (t i) (nz i) (l i)
  let K := G.extend (fun i => nat ((a i).e (win i)))
  have h : Access G K id := (Access.refl _).ext
  have m : K.PlaceID a win := ⟨K.here.right,b.basis.sites.name.count _⟩
  have s := b.basis.sites.pull h
  have q := h.comp s.access
  exact s.every (fun i w => (a i).beats (t i) (win i) w (l i) (r i))
    ((b.pull q).beats (x:=fun j => win j.i) (fun _ => Profile.best_mem ..)
      (Idx.pull m s.access) (y:=Item.x) (fun j => j.mem) s.code (z.pull q) (y.pull q))

theorem Shifted.split (b : G.Shifted a t) (nz : ∀ i, (a i).L ≠ [])
    (z : G.Idx l) (y : G.Idx r) (d : G.Idx k) :
    G.Paid (fun i => bit ((a i).split (t i) (nz i) (l i) (r i) (k i))) (fun i => (a i).b) := by
  apply (b.whole nz z y).finish
  let K := G.extend (fun i => flag ((a i).whole (t i) (nz i) (l i) (r i)))
  have h : Access G K id := (Access.refl _).ext
  have u : K.Check (fun i => (a i).whole (t i) (nz i) (l i) (r i)) := K.here.right
  exact ((Check.lt (Idx.const K 0) (d.pull h)).and
    ((Check.lt (z.increment.pull h) (y.pull h)).and u.neg)).bool.asFast.same (fun i =>
      congrArg bit (Bool.eq_iff_iff.mpr (by simp [Profile.split])))

end Planar.SCPU.Ctx
