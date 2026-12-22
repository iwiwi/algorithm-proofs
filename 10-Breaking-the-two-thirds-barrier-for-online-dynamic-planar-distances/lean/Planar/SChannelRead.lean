module
public import Planar.SStatic

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell RExtension
open scoped Classical
variable {I : Type} {G : Ctx I} {b : I → Board} {e : ∀ i, (b i).p.D}
  {A : I → Type} {f : ∀ i, A i → Nat} {L : ∀ i, List (A i)}
  {p c : I → Nat} {code : ∀ i, (b i).p.A.Code (p i) (c i)}

theorem Roster.vec (a : G.Roster f L) (z : G.Small (fun i => (L i).length)) :
    G.Vec (fun i x => nat (f i x)) L := ⟨(pack a.list z.count).quick z,z.count⟩

theorem Roster.read (a : G.Roster f L) (z : G.Small (fun i => (L i).length))
    {k : I → Nat} (j : G.Idx k) (m : ∀ i, k i < (L i).length) :
    G.Idx (fun i => f i ((L i)[k i]'(m i))) :=
  ⟨(a.vec z).read j m,a.name.count _⟩

theorem Ribbon.channel (a : G.Ribbon b) (g : G.Idx (fun i => (b i).d.key (e i)))
    (W k : Nat) :
    G.Num (fun i => ((b i).atlas.channels W k).val (e i)) := by
  let x i := (b i).atlas.holes
  let p i := k/W < (x i).length ∧ k%W < (x i).length
  have h := a.survey.small
  have y := a.holeList
  have m := (y.vec h).size
  have u : G.Check p := (Check.lt (Idx.const _ _) m).and (Check.lt (Idx.const _ _) m)
  refine ⟨u.sides ?_ ?_,Count.abs ((Count.const G 1).mono ?_)⟩
  · have t := Access.use G (Subtype.val : Subtype p → I)
    have r := y.pull t
    have v := h.pull t
    have j := r.read v (Idx.const _ (k/W)) (fun i => i.property.1)
    have z := r.read v (Idx.const _ (k%W)) (fun i => i.property.2)
    exact ((a.pull t).path j z (g.pull t)).1.same (by
      intro i
      have l : k/W < (b i.val).atlas.holes.length := i.property.1
      have d : k%W < (b i.val).atlas.holes.length := i.property.2
      simp only [Atlas.channels,List.getElem?_eq_getElem l,List.getElem?_eq_getElem d];rfl)
  · apply (Num.const _ 0).1.same
    intro i
    have h : ¬(k/W < (b i.val).atlas.holes.length ∧ k%W < (b i.val).atlas.holes.length) := i.property
    by_cases t : k/W < (b i.val).atlas.holes.length
    · have w : (b i.val).atlas.holes.length ≤ k%W := by omega
      simp [Atlas.channels,List.getElem?_eq_getElem t,List.getElem?_eq_none w,Atlas.vacant]
    · simp [Atlas.channels,List.getElem?_eq_none (Nat.le_of_not_lt t),Atlas.vacant]
  · intro i
    have := ((b i).atlas.channels W k).unit (e i)
    omega

theorem Ribbon.signal (a : G.Ribbon b) (v : G.Idx p)
    (m : G.Idx (fun i => (b i).d.key (e i)))
    (z : G.Idx (fun i => (code i).low (e i))) (W k : Nat) :
    G.Num (fun i => (stack (code i) (b i).p.h ((b i).atlas.channels W) k).signal (e i)) := by
  induction k with
  | zero =>
    exact (z.int.sub v.int).same (fun i => by rw [low,stack];omega)
  | succ k ih =>
    have g := v.enlarge a.h k
    exact ((g.radix a.h).int.mul ih).add (g.int.mul (a.channel m W k))

theorem Ribbon.stack (a : G.Ribbon b) (v : G.Idx p)
    (m : G.Idx (fun i => (b i).d.key (e i)))
    (z : G.Idx (fun i => (code i).low (e i))) (W k : Nat) :
    G.Idx (fun i => (RExtension.stack (code i) (b i).p.h ((b i).atlas.channels W) k).low (e i)) :=
  ((v.enlarge a.h k).int.add (a.signal v m z W k)).natural

theorem Count.enlarge (a : G.Count p) (u : G.Count c) (k : Nat) :
    G.Count (fun i => RExtension.enlarge (p i) (c i) k) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have r := (ih.mul (((Count.const G 2).mul u).add (Count.const G 1))).add (Count.const G 1)
    exact ih.mul r

end Planar.SCPU.Ctx
