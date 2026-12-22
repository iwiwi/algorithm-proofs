module
public import Planar.SEnds

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QBox QOrder
open scoped Classical

variable {I : Type} {G : Ctx I} {n m : I → Nat} {X Y : I → List Nat}
    {p : I → Plane} {b : ∀ i, Bands (p i)} {c : I → Int}

theorem filtered {A : I → Type} {L : ∀ i, List (A i)} {code : ∀ i, A i → Cell}
    (xs : G.Fast (fun i => seq (code i) (L i))) (P : ∀ i, A i → Prop)
    (check : (G.atItem L code).Test (fun i => decide (P i.i i.x))) :
    G.Paid (fun i => seq (code i) (part (L i) (P i))) (fun i => (L i).length) :=
  keepList xs (fun i x => decide (P i x)) check

abbrev atNat (G : Ctx I) (L : I → List Nat) := G.atItem (A:=fun _ => Nat) L (fun _ => nat)
abbrev NatItem (L : I → List Nat) := Item (A:=fun _ => Nat) L

theorem atNatIdx (q : G.Count n) (w : ∀ i, inside (X i) (n i)) :
    (G.atNat X).Idx Item.x :=
  ⟨(G.atNat X).here.right,(q.use (Item.i (A:=fun _ => Nat) (L:=X))).mono
    (fun i => Nat.le_of_lt (w _ _ i.mem))⟩

structure EndsAt (G : Ctx I) {p : I → Plane} (b : ∀ i, Bands (p i)) (X Y : I → List Nat) : Prop where
  data : ∀ i, Data (b i) (X i) (Y i)
  ok : ∀ i, Y i ≠ []
  top : G.Num (fun i => (b i).top)
  side : ∀ z, (G.atNat X).Num (fun j => (b j.i).w j.x (Ends.side z (Y j.i)))

theorem EndsAt.pass (v : G.EndsAt b X Y) (x : G.Fast (fun i => seq nat (X i))) :
    G.Paid (fun i => seq nat (QBox.pass (b i) (X i) (Y i))) (fun i => (X i).length) := by
  apply filtered (A:=fun _ => Nat) (code:=fun _ => nat) (L:=X) x
    (fun i => mixed (b i) (Y i))
  apply Test.same ((v.side false).eq (v.side true)).neg
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  exact (Ends.mixed_iff (v.data _) (v.ok _) j.mem).symm

theorem EndsAt.shade (v : G.EndsAt b X Y) (x : G.Fast (fun i => seq nat (X i)))
    (y : G.Fast (fun i => seq nat (Y i))) (q : G.Num c) :
    G.Paid (fun i => box (colored (b i) (X i) (Y i) (c i))) (fun i => (X i).length) := by
  have z := q.pull (G.item_access (A:=fun _ => Nat) X (fun _ => nat))
  have t := ((v.side false).eq z).and ((v.side true).eq z)
  refine Paid.pair (filtered (A:=fun _ => Nat) (code:=fun _ => nat) (L:=X) x
    (fun i k => stable (b i) (Y i) k (c i)) (t.same ?_)) (y.paid _)
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact (Ends.stable_iff _ (v.data _) (v.ok _) i.mem).symm

noncomputable def bandOutput {p : Plane} (b : Bands p) (X Y : List Nat) :=
  pair (seq nat (QBox.pass b X Y)) (seq box (levels b X Y))

theorem EndsAt.run (v : G.EndsAt b X Y) (x : G.Fast (fun i => seq nat (X i)))
    (y : G.Fast (fun i => seq nat (Y i))) :
    G.Paid (fun i => bandOutput (b i) (X i) (Y i)) (fun i => (X i).length) :=
  (v.pass x).pair ((v.shade x y v.top).pair ((v.shade x y (v.top.sub (Num.const _ 2))).pair
     ((v.shade x y (v.top.sub (Num.const _ 4))).pair (G.null.paid _))))

theorem BandsAt.nonempty (v : G.BandsAt b X Y) (x : G.Fast (fun i => seq nat (X i)))
    (y : G.Fast (fun i => seq nat (Y i))) (u : G.Count n) (w : G.Count m)
    (s : ∀ i, inside (X i) (n i)) (t : ∀ i, inside (Y i) (m i)) (ok : ∀ i, Y i ≠ []) :
    G.Paid (fun i => bandOutput (b i) (X i) (Y i)) (fun i => (X i).length+(Y i).length) := by
  let H := G.extend (fun i => pair (nat (Ends.side false (Y i))) (nat (Ends.side true (Y i))))
  have a : Access G H id := (Access.refl G).ext
  have r : H.EndsAt b X Y := by
    refine ⟨v.data,ok,v.top.pull a,?_⟩
    intro z
    have q : H.Idx (fun i => Ends.side z (Y i)) := by
      refine ⟨?_,(w.pull a).mono (fun i => Ends.side_le _ (t i))⟩
      cases z
      · exact H.here.right.left
      · exact H.here.right.right
    have l : Access H (H.atNat X) Item.i := item_access ..
    exact v.wind (a.comp l) (atNatIdx (u.pull a) s) (q.pull l) Item.mem
      (fun j => Ends.side_mem z (ok _))
  apply (((side false y w t).pair (side true y w t)).le
    (t:=fun i => (X i).length+(Y i).length) (fun _ => Nat.le_add_left ..)).bind
  exact (r.run (x.pull a) (y.pull a)).le (fun _ => Nat.le_add_right ..)

theorem BandsAt.run (v : G.BandsAt b X Y) (x : G.Fast (fun i => seq nat (X i)))
    (y : G.Fast (fun i => seq nat (Y i))) (u : G.Count n) (w : G.Count m)
    (s : ∀ i, inside (X i) (n i)) (t : ∀ i, inside (Y i) (m i)) :
    G.Paid (fun i => bandOutput (b i) (X i) (Y i)) (fun i => (X i).length+(Y i).length) := by
  apply branch (Fast.listEmpty (A:=fun _ => Nat) (L:=Y) (code:=fun _ => nat) y)
  · let H := G.on (fun i => (Y i).isEmpty = true)
    have z := (x.use (Subtype.val : {i // (Y i).isEmpty = true} → _)).pair H.null
    apply Fast.paid
    apply Fast.same (H.null.pair (z.pair (z.pair (z.pair H.null))))
    intro j
    have h : Y j = [] := by simpa using j.property
    simp only [bandOutput,h,(Ends.empty _ _ _).1,(Ends.empty _ _ _).2,Cell.cons,Cell.empty]
    rfl
  · let U := {i // (Y i).isEmpty = false}
    have a := Access.use G (Subtype.val : U → I)
    have m₁ := v.pull a (U:=fun i => X i) (V:=fun i => Y i)
      (fun _ => List.Subset.refl _) (fun _ => List.Subset.refl _)
    exact m₁.nonempty (x.pull a) (y.pull a) (u.pull a) (w.pull a)
      (fun i => s i) (fun i => t i) (fun i => by simpa using i.property)

end Planar.SCPU.Ctx
