module
public import Planar.SMaybe

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
open Planar.QMinimum (Tree Score)
universe u v
variable {I J : Type u} {G : Ctx I} {H : Ctx J} {f : J → I}
    {l r t : I → Tree} {k m : I → Nat} {d : I → Score}

theorem Access.refl (G : Ctx I) : Access G G id := ⟨fun _ => rfl,G.here⟩
theorem Access.use (G : Ctx I) (f : J → I) : Access G (G.use f) f :=
  ⟨fun _ => rfl,(G.use f).here⟩
theorem Access.ext {Y : J → Cell} (a : Access G H f) : Access G (H.extend Y) f :=
  ⟨a.size,a.env.ext Y⟩

namespace Walk
structure Slot (t : I → Tree) where
  i : I
  z : Tree
  depth : z.height ≤ (t i).height
  size : Tree.bound z ≤ Tree.bound (t i)

def ctx (G : Ctx I) (t : I → Tree) :=
  (G.use (Slot.i (t:=t))).extend fun s => Tree.store s.z

theorem access (G : Ctx I) (t : I → Tree) :
    Access G (ctx G t) Slot.i := extend_access ..

theorem sub (a : G.Tr t) : (ctx G t).Tr Slot.z :=
  ⟨(ctx G t).here.right,(a.depth.pull (access G t)).le Slot.depth,
   (a.bound.pull (access G t)).mono Slot.size⟩

def step (s : Slot t) (j : Nat) : Slot t :=
  if Tree.cut s.z ≤ j then
    ⟨s.i,s.z.left,Nat.le_trans (Tree.left_short _) s.depth,
      Nat.le_trans (Tree.left_bound _) s.size⟩
  else
    ⟨s.i,s.z.right,Nat.le_trans (Tree.right_short _) s.depth,
      Nat.le_trans (Tree.right_bound _) s.size⟩

theorem step_i (s : Slot t) (j : Nat) : (step s j).i = s.i := by unfold step;split <;> rfl
theorem step_z (s : Slot t) (j : Nat) :
    (step s j).z = if Tree.cut s.z ≤ j then s.z.left else s.z.right := by
  unfold step;split <;> rfl

theorem run (a : G.Tr t) (b : G.Idx k) :
    (ctx G t).Fast (fun s => token (s.z.pick (k s.i))) := by
  have tree := sub a
  have q := tree.cut.le (b.pull (access G t))
  have go := (Tr.choose q tree.left tree.right).rep
  refine Paid.quick (whileFast tree.split (fun s => step s.val (k s.val.i)) ?_ ?_ ?_ ?_ ?_)
    tree.depth
  · apply Fast.same (((ctx G t).here.left.pair go).use Subtype.val)
    intro s
    simp only [ctx,shift,extend,use,head,step_i,step_z,decide_eq_true_eq]
  · apply Fast.same (tree.rep.use Subtype.val)
    rintro ⟨s,p⟩
    change Tree.split s.z = false at p
    change Tree.store s.z = token (s.z.pick _)
    cases h : s.z <;> simp [h,Tree.split] at p <;> rfl
  · rintro ⟨s,p⟩
    dsimp only
    rw [step_i,step_z]
    change Tree.split s.z = true at p
    cases h : s.z <;> simp [h,Tree.split] at p
    simp only [Tree.pick,Tree.cut,Tree.left,Tree.right]
    split <;> rename_i hcut <;> simp [hcut]
  · intro s
    change G.size (step s.val _).i = G.size s.val.i
    rw [step_i]
  · rintro ⟨s,p⟩
    dsimp only
    rw [step_z]
    change Tree.split s.z = true at p
    cases h : s.z <;> simp [h,Tree.split] at p
    split <;> simp [Tree.left,Tree.right,Tree.height] <;> omega

def start (t : I → Tree) (i : I) : Slot t := ⟨i,t i,Nat.le_refl _,Nat.le_refl _⟩
end Walk

theorem Tr.pick (a : G.Tr t) (b : G.Idx k) :
    G.Opt (fun i => (t i).pick (k i)) :=
  ⟨(Walk.run a b).pull (r:=Walk.start t) ⟨fun _ => rfl,a.rep.add⟩,
   a.bound.mono (fun _ => Tree.pick_bound _ _)⟩

def Grid (G : Ctx I) (d : I → Score) :=
  ∀ ⦃J : Type u⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j k : J → Nat⦄,
   Access G H f → H.Idx j → H.Idx k → H.Num (fun w => d (f w) (j w) (k w))

theorem Grid.pull (a : G.Grid d) (k : Access G H f) : H.Grid (fun j => d (f j)) :=
  fun ⦃_ _ _ _ _⦄ h x y => a (k.comp h) x y

theorem Grid.transpose (a : G.Grid d) : G.Grid (fun i => QMinimum.transpose (d i)) :=
  fun ⦃_ _ _ _ _⦄ h x y => a h y x

theorem Tr.test (a : G.Grid d) (x : G.Tr l) (y : G.Tr r) :
    G.Probes (fun i => Tree.test (d i) (l i) (r i)) := by
  intro J H f k s j
  have l₁ := (x.pull s).pick j
  have r₁ := (y.pull s).pick j
  have v := (a s l₁.num j).le (a s r₁.num j)
  refine (l₁.present.and (r₁.present.neg.or v)).same ?_
  intro i
  dsimp only [Tree.test]
  cases (l (f i)).pick (k i) <;> cases (r (f i)).pick (k i) <;> rfl

theorem Tr.combine (a : G.Grid d) (h : G.Idx m) (x : G.Tr l) (y : G.Tr r) :
    G.Tr (fun i => Tree.combine (d i) (m i) (l i) (r i)) :=
  Tr.node (bisect (Tr.test a x y) h) x y

theorem cut_limit (q : QBisect.Test) (m : Nat) : (QBisect.find q m).1 ≤ m :=
  Search.bounded (I:=Unit) (fun _ => q) (Search.init (fun _ => m) ())

end Planar.SCPU.Ctx
