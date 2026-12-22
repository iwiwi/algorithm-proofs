module
public import Planar.SNumber

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

theorem unit_add {D : Type} (v : D → Int) (unit : ∀ x, -1 ≤ v x ∧ v x ≤ 1)
    (xs : List D) : (QCircuit.add xs v).natAbs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [QCircuit.cons,List.length_cons]
    have := unit x;omega

theorem turn_unit {p : Piece} {m} (L : p.A.Listing p.face m)
    {x y} (a : Compass p.G x y) (n) (d) :
    -1 ≤ L.turn n d * a.val d ∧ L.turn n d * a.val d ≤ 1 := by
  unfold Listing.turn light
  split
  · rw [Int.one_mul];exact a.unit _
  · rw [Int.zero_mul];decide

theorem turn_bound {p : Piece} {m} (L : p.A.Listing p.face m)
    {x y} (a : Compass p.G x y) (n) : (a.turn L n).natAbs ≤ p.h :=
  Nat.le_trans (unit_add _ (turn_unit (p:=p) L a n) _) (Nat.le_of_eq p.G.darts.length)

namespace Ctx
variable {I : Type} {G : Ctx I} {b : I → Board} {v : I → Net} {a : ∀ i, (v i).A.Tree}
    {A : I → Type} {d : ∀ i, Dict (A i)} {p : I → Prop}
    {x : ∀ i, (v i).V} {u : ∀ i, (v i).D}
    {e : ∀ i, (b i).p.D} {j k z : ∀ i, (b i).p.F}
    {n : I → Nat}

theorem Enum.sumUnit (h : G.Enum d) (y : ∀ i, Index (A i) (n i))
    (w : ∀ i, A i → Int) (ok : ∀ i x, -1 ≤ w i x ∧ w i x ≤ 1)
    (s : (G.each d).Num (fun j => w j.i j.x)) :
    G.Num (fun i => QCircuit.add (y i).list (w i)) := by
  let t i xs := atom (QCircuit.add xs (w i))
  let e i x := nat ((d i).key x)
  have p : G.Paid (fun i => t i (d i).xs) (fun i => (d i).size) := by
    apply foldLinear h.ro.list t (Num.const G 0).1
    let H := G.withTail (fun i => (d i).xs) e t
    have z := tail_access G (fun i => (d i).xs) e t
    have m : H.Num (fun j => QCircuit.add j.xs (w j.i)) :=
      ⟨H.here.right,Count.abs ((h.few.pull (h.access.comp z)).count.mono
        (fun j => Nat.le_trans (unit_add _ (ok j.i) j.xs) j.tail.length_le))⟩
    exact ((s.pull z).add m).1.same (fun j => congrArg atom (QCircuit.cons ..).symm)
  refine ⟨(p.quick h.few).same (fun i => congrArg atom (add_perm ((d i).perm (y i)) _)),
    Count.abs ((h.card y).2.mono (fun i => Nat.le_trans (unit_add _ (ok i) _)
      (Nat.le_of_eq (y i).length)))⟩

theorem Check.light (h : G.Check p) : G.Num (fun i => QCircuit.light (p i)) :=
  (h.choose (Idx.const _ 1) (Idx.const _ 0)).int.same
    (by intro i;unfold QCircuit.light;split <;> rfl)

theorem TreeRead.current (t : G.TreeRead v a) (l : G.Idx (fun i => (v i).v.key (x i)))
    (m : G.Idx (fun i => (v i).d.key (u i))) :
    G.Num (fun i => (a i).current (x i) (u i)) :=
  ((t.up m).and (t.under (t.net.vertex m) l)).light.sub
    ((t.up (t.net.rev m)).and (t.under (t.net.dest m) l)).light

theorem Ribbon.firstFace (_ : G.Ribbon b) (p : G.Idx (fun i => (b i).f.key (j i))) :
    G.Idx (fun i => (b i).f.key ((b i).p.face (((b i).line (j i)).first))) :=
  p.same (fun i => congrArg _ ((b i).start_face _).symm)

theorem Ribbon.path (t : G.Ribbon b) (p : G.Idx (fun i => (b i).f.key (j i)))
    (q : G.Idx (fun i => (b i).f.key (k i))) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Num (fun i => ((b i).path (j i) (k i)).val (e i)) :=
  (t.net.dual.tree (t.firstFace p)).current (t.firstFace q) m

theorem Ribbon.turnDart (t : G.Ribbon b) (r : G.Idx (fun i => (b i).f.key (z i)))
    (m : G.Idx (fun i => (b i).d.key (e i))) (l : G.Idx n)
    (h : ∀ i, n i < (b i).p.rim (z i)) :
    G.Num (fun i => ((b i).line (z i)).turn (n i) (e i)) := by
  have test := t.net.f.eq r (t.net.face m)
  refine ((test.and (Check.le l (t.number m))).same (q:=fun i =>
    (b i).p.face (((b i).line (z i)).first) = (b i).p.face (e i) ∧
    ((b i).line (z i)).number (n i) ≤ offset (b i).p.A.next
      (((b i).line (z i)).first) (e i)) ?_).light
  intro i
  change z i = (b i).p.face (e i) ∧ n i ≤ _ ↔ (b i).p.face ((b i).start (z i)) = _ ∧
    offset _ _ (QFace.visit _ _ _) ≤ _
  simp only [Board.line]
  rw [(b i).numbered (z i) (h i),(b i).start_face]
  exact and_congr_right (fun eq => by rw [eq])

theorem Ribbon.turn (t : G.Ribbon b) (p : G.Idx (fun i => (b i).f.key (j i)))
    (q : G.Idx (fun i => (b i).f.key (k i))) (r : G.Idx (fun i => (b i).f.key (z i)))
    (l : G.Idx n) (h : ∀ i, n i < (b i).p.rim (z i)) :
    G.Num (fun i => ((b i).path (j i) (k i)).turn ((b i).line (z i)) (n i)) := by
  have a := t.net.d.access
  have v := t.pull a
  have y := t.net.d.idx
  exact t.net.d.sumUnit (fun i => (b i).p.G.darts)
    (fun i e => ((b i).line (z i)).turn (n i) e * ((b i).path (j i) (k i)).val e)
    (fun i => turn_unit (p:=(b i).p) _ _ _)
    ((v.turnDart (r.pull a) y (l.pull a) (fun _ => h _)).mul (v.path (p.pull a) (q.pull a) y))

end Ctx
end Planar.SCPU
