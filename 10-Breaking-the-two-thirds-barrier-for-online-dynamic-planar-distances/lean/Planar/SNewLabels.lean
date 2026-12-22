module
public import Planar.SWarm

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece Credit
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (t : Nat)
def material (x : a.R) := if a.refresh u p x then a.h else 0
theorem material_eq :
    total (a.material u p) a.d.rows.xs = a.h * a.ix.count (a.refresh u p) := by
  unfold Index.count Index.mass ix
  rw [Dict.order,←total_scale]
  apply total_congr
  intro x _;unfold material;split <;> simp

theorem cost_le : total (a.material u p) a.d.rows.xs ≤ a.bill u p t := by
  rw [material_eq]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ_of_le (a.refresh_le u p t)))
    (a.production ..)

end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {t k : I → Nat}
  {x : ∀ i, (a i).R}

structure Recovered (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) (t : I → Nat) : Prop where
  used : G.Loaded a u p t
  rep : G.Fast (fun i => (a i).steps (u i) (p i))

theorem Recovered.pull (b : G.Recovered a u p t) (h : Access G H f) :
    H.Recovered (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) (fun j => t (f j)) :=
  ⟨b.used.pull h,b.rep.pull h⟩

theorem Recovered.fill (b : G.Recovered a u p t) : G.Refill a u p t := b.used.fill
theorem Recovered.step (b : G.Recovered a u p t) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Fast (fun i => (a i).step (u i) (p i) (k i)) :=
  (b.rep.get v).same (fun i => Trie.entry _ (l i))

theorem Recovered.cold (b : G.Recovered a u p t) (m : G.Slot a x)
    (y : ∀ i, (a i).cold (u i) (p i) (x i)) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Fast (fun i => nat ((a i).price ((a i).sourceAt (u i) (k i)) ((a i).addr (x i)))) :=
  ((b.step v l).right.get (b.fill.old.area.point m)).same (fun i =>
    sparse.entry (a i).d.b.a.inj
      (((a i).d.b.p.G.vertices.mem _ _).mpr (((a i).chosen ..).mpr (y i))) _)

theorem Recovered.fetch (b : G.Recovered a u p t) (m : G.Slot a x) (v : G.Idx k)
    (l : ∀ i, k i < (a i).len (u i)) :
    G.Fast (fun i => nat ((a i).price ((a i).sourceAt (u i) (k i)) ((a i).addr (x i)))) := by
  apply (b.fill.prom.shared (v:=fun i => (a i).addr (x i)) (b.fill.old.area.point m)).sides
  · let T := {i // (a i).shared (p i) ((a i).addr (x i))}
    have h := Access.use G (Subtype.val : T → I)
    exact ((b.fill.pull h).shared (x:=fun j : T => x j.val) (Idx.pull m h)
      (fun j => j.property) (v.pull h) (fun _ => l _)).1
  · let T := {i // ¬(a i).shared (p i) ((a i).addr (x i))}
    have h := Access.use G (Subtype.val : T → I)
    apply (b.fill.guard.covered (x:=fun j : T => x j.val) h (Idx.pull m h)).sides
    · let U := {j : T // (a j.val).covered (u j.val) (x j.val)}
      have r := h.comp (Access.use (G.use (Subtype.val : T → I)) (Subtype.val : U → T))
      exact ((b.fill.guard.pull r).price (x:=fun j : U => x j.val.val)
        (Idx.pull m r) (fun i => i.property)
        (v:=fun j : U => (a j.val.val).sourceAt (u j.val.val) (k j.val.val))
        (Idx.pull (b.fill.guard.loc.sourceAt v l) r)
        (fun i => (a _).source_mem _ _ (l _))).1
    · let U := {j : T // ¬(a j.val).covered (u j.val) (x j.val)}
      have r := h.comp (Access.use (G.use (Subtype.val : T → I)) (Subtype.val : U → T))
      exact (b.pull r).cold (x:=fun j : U => x j.val.val)
        (Idx.pull m r) (fun i => ⟨i.val.property,i.property⟩) (v.pull r) (fun _ => l _)

theorem Recovered.vector (b : G.Recovered a u p t) (m : G.Slot a x) :
    G.Paid (fun i => (a i).vector (u i) (x i)) (fun i => (a i).h) := by
  have h := atPlace_access G (fun i => (a i).len (u i))
  have v := b.fill.old.len
  exact (v.array (f:=fun i k => nat ((a i).price ((a i).sourceAt (u i) k) ((a i).addr (x i))))
    ((b.pull h).fetch (x:=fun j : Place (fun i => (a i).len (u i)) => x j.i) (Idx.pull m h) (atPlace_idx v.2)
      (fun j => j.below))).le (fun i => (a i).width (u i))

theorem Refilled (b : G.Refill a u p t) :
    G.Checks a (fun i => (a i).explicit (u i) ((a i).fillAt (u i) (p i))) :=
  fun ⦃_ _ _ _⦄ h m => (b.new h m).or (b.guard.covered h m).neg

theorem Recovered.column (b : G.Recovered a u p t) (m : G.Slot a x) :
    G.Paid (fun i => ((a i).field (u i) ((a i).fillAt (u i) (p i)) (x i)).tail)
      (fun i => (a i).material (u i) (p i) (x i)) := by
  apply (b.fill.old.survivors.checks (x:=x) (Access.refl _) m).branch
  · let T := {i // p i (x i)}
    have h := Access.use G (Subtype.val : T → I)
    refine ((b.fill.old.survivors.copy (x:=fun j : T => x j.val) h (Idx.pull m h)
      (fun i => i.property)).paid _).same ?_
    intro j
    have r := b.fill.old.kept _ _ j.property
    simp only [Shore.field,Shore.explicit,r,true_or,ite_true];rfl
  · let T := {i // ¬p i (x i)}
    have h := Access.use G (Subtype.val : T → I)
    apply (Refilled b.fill (x:=fun j : T => x j.val) h (Idx.pull m h)).branch
    · let U := {j : T // (a j.val).explicit (u j.val) ((a j.val).fillAt (u j.val) (p j.val)) (x j.val)}
      have r := h.comp (Access.use (G.use (Subtype.val : T → I)) (Subtype.val : U → T))
      refine (((b.pull r).vector (x:=fun j : U => x j.val.val) (Idx.pull m r)).le ?_).same ?_
      · intro i;dsimp only;rw [Shore.material,ite_eq_left ⟨i.val.property,i.property⟩];exact Nat.le_refl _
      · intro i;simp only [Shore.field,ite_eq_left i.property];rfl
    · refine ((G.null.use Subtype.val).use Subtype.val).paid _ |>.same ?_
      intro i;simp only [Shore.field,ite_eq_right i.property];rfl

theorem Recovered.field (b : G.Recovered a u p t) (m : G.Slot a x) :
    G.Paid (fun i => (a i).field (u i) ((a i).fillAt (u i) (p i)) (x i))
      (fun i => (a i).material (u i) (p i) (x i)) := by
  apply Paid.same (((b.fill.new (x:=x) (Access.refl _) m).asFast.paid _).pair (b.column m))
  intro i;rfl

theorem Recovered.labels (b : G.Recovered a u p t) :
    G.Paid (fun i => (a i).labels (u i) ((a i).fillAt (u i) (p i)))
      (fun i => (a i).bill (u i) (p i) (t i)) := by
  have y := b.fill.old.area
  have g := y.rows.rows
  exact (g.build (fun i => (a i).field (u i) ((a i).fillAt (u i) (p i)))
    (fun i => (a i).material (u i) (p i))
    ((b.pull g.access).field (x:=Item.x (A:=fun i => (a i).R) (L:=fun i => (a i).d.rows.xs)) g.code)).weaken
    ((y.count.more (fun i => Nat.le_trans (y.unit.le 9 11 (by decide) i)
      ((a i).setup_le (u i) (p i) (t i)))).add (Bound.le _ (fun i => (a i).cost_le (u i) (p i) (t i))))

end Ctx
end Planar.SCPU
