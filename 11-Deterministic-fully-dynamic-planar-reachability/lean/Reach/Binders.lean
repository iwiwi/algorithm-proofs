module
public import Reach.Banks

@[expose] public section

/-! Choose an explicit route and compute the contribution read at
each old stop. A closed face avoiding the old stops has only padding. -/
namespace Reach.Tape
open Flux Words Ribbons
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {t : Ledger R C} {m : DoublePins C → DoublePins C}

def linkedAt (z : Union R C) (x : DoublePins C) : Option (Strip R C) :=
  if h : R.keep (mergedPins C x).1 = true then some ⟨_,h,(z.joint.inside x).2⟩ else none

theorem route (z : Union R C) (h : Filed t m) :
    ∃ w : Route t, w.via = linkedAt z := by
  obtain ⟨l,nd,all⟩ := directory z.joint.inj (fun _ => all_slots R.page.region.labels _)
  let cells := fun j => l.filter (fun x => decide (t.face x = j))
  refine ⟨⟨linkedAt z,cells,h.banks.diff,?_,fun _ => nd.sublist List.filter_sublist,
    fun j x => by simp [cells,all]⟩,rfl⟩
  intro x e
  rw [h.banks.touches z,linkedAt]
  split
  · rename_i bit
    rw [Option.some.injEq]
    constructor
    · intro q; exact (congrArg Subtype.val q).symm
    · exact fun s => Subtype.ext s.symm
  · rename_i off
    exact ⟨fun y => False.elim (by cases y),fun q =>
      False.elim (off (q ▸ e.property.1))⟩

variable {w : Route t}

theorem read_one (z : Union R C) (g : Pairing R C m)
    (v : w.via = linkedAt z) (s : Splice w E)
    (bands : s.link = Subtype.val) (gaps : s.gap = gap (oldSet C) (arcBoth C)) :
    gap R.keep (pass (mergedPins C) m (arcBoth C)) = block w s := by
  funext x
  rw [gap,g.read_pass,block,v,bands,gaps]
  cases e : R.keep (mergedPins C x).1 <;> simp [linkedAt,e,gap]

structure Ready (s : Splice w E) : Prop where
  strips : s.link = Subtype.val
  old : s.gap = gap (oldSet C) (arcBoth C)
  hide : ∀ j, s.padding j = [] ∨ ∃ i, s.padding j ∈ (C i).rest
  expand : Expansion s R.words R.page.intervals
  exposed : R.page.two = true → ∀ j, ∃ x, t.face x = R.page.f j

variable [DecidableEq E]

theorem fill (z : Union R C) (g : Pairing R C m)
    (h : Filed t m) (w : Route t) (j : F) :
    ∃ pad, (pad = [] ∨ ∃ i, pad ∈ (C i).rest) ∧
      (R.words j).Perm ((w.cells j).flatMap (gap R.keep (pass (mergedPins C) m (arcBoth C))) ++ pad) := by
  classical
  by_cases hit : imageOf (Union.face R C m) j
  · refine ⟨[],.inl rfl,?_⟩
    rw [List.append_nil]
    exact g.tally_face R.page.region (R.page.visits.visits j) (w.nd j)
      (fun x => by rw [w.occurs,h.target]; rfl) hit
  have empty : w.cells j = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr (fun x k => hit ⟨x,?_⟩)
    rw [← h.target]
    exact (w.occurs j x).mp k
  rw [empty,List.flatMap_nil]
  rcases z.inherited g hit with e|⟨i,b,f,a⟩
  · exact ⟨[],.inl rfl,by simp [e]⟩
  · exact ⟨b,.inr ⟨_,f⟩,a⟩

theorem splice (z : Union R C) (g : Pairing R C m)
    (h : Filed t m) (w : Route t) (v : w.via = linkedAt z) :
    ∃ s : Splice w E, Ready s := by
  have get := fill z g h w
  obtain ⟨chunks,exp⟩ := g.all_chunks R.page.pins R.page.compress R.page.band
  let s : Splice w E := ⟨Subtype.val,gap (oldSet C) (arcBoth C),
      fun j => Classical.choose (get j),chunks⟩
  have eq := read_one z g v s rfl rfl
  refine ⟨s,rfl,rfl,fun j => (Classical.choose_spec (get j)).1,
      ⟨fun j => ?_,fun j => ?_⟩,fun on j => ?_⟩
  · rw [← eq]
    exact (Classical.choose_spec (get j)).2
  · rw [← eq]; exact exp _
  · rw [h.target]
    exact g.exposed R.page.pins _ (R.page.choice.pair on j)

end Reach.Tape
