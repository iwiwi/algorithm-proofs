module
public import Reach.PollChange

@[expose] public section

/-! Reflection of all walks between promoted endpoints. The artificial spokes are never usable as directed arcs. Loops need no physical edge. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Flux Tape Thirds
variable {c : Apex.Shape g} {D : Rails.Bank} {Z : Rails.Overlay}

theorem image_path (c : Apex.Shape g) {s t : Dart c.E}
    (v : Path (graphOf c.f.ends (c.f.dir (allowed c L))) s t) :
    Path (still g.raw L) (c.v (site c.f.p s)) (c.v (site c.f.p t)) := by
  have r : Path (graphOf c.f.p (allowed c L)) (site c.f.p s) (site c.f.p t) :=
    v.map (site c.f.p) (fun _ _ h => c.f.project _ h)
  apply r.map c.v
  rintro _ _ ⟨z,e,rfl,rfl⟩
  exact .edge ((direction ..).mp e)

theorem travel (c : Apex.Shape g) {s t : Dart c.E}
    (v : Path (still g.raw L) x y)
    (vs : c.v (site c.f.p s) = x) (vt : c.v (site c.f.p t) = y) :
    Path (graphOf c.f.ends (c.f.dir (allowed c L))) s t := by
  induction v generalizing t with
  | nil => exact c.f.along _ (c.proof.vertex (vs.trans vt.symm))
  | @step a b _ e ih =>
    by_cases h : a = b
    · exact ih (vt.trans h.symm)
    have q : Wave.arc (Apex.augmented g) a b :=
      Apex.aug.mpr (.inl ⟨DF.sym_iff.mpr (.inl e.1),h⟩)
    obtain ⟨z,m⟩ := (c.proof.image _).mp q
    have l : c.v (site c.f.p z) = a := congrArg Prod.fst m
    have r : c.v (site c.f.p (twin z)) = b := congrArg Prod.snd m
    have on : allowed c L z = true := by rwa [direction,l,r]
    exact ((ih l).step (c.f.radial _ z on)).trans
      (c.f.along _ (c.proof.vertex (r.trans vt.symm)))

def graph (g : Source) (L : List Cmd) (R a b h D Z) :=
  Rails.exposedGraph D Z (mask g L) (Apex.rows g) (Apex.marks g R) a b h (pins g L)

theorem pointwise (p : 0 < R) (s : 6 ≤ a) (t : Valid g L)
    (q : Rails.Correct (Apex.rows g) (Apex.marks g R) (mask g L) (pins g L) a b (h+1) D Z)
    (l : mention L x) (r : mention L y) :
    Path (Wave.arc (graph g L R a b h D Z)) (node g x) (node g y) ↔ Path (still g.raw L) x y := by
  obtain ⟨c⟩ := Apex.component g
  obtain ⟨_,m⟩ := Apex.base c p
  have d := m.query_exact (ready g p) (pins_live p t) s (switched_on c L) q
  obtain ⟨z,e,i⟩ := aligned c (t.lt l)
  obtain ⟨w,f,j⟩ := aligned c (t.lt r)
  rw [graph,d _ _ (pins_cover l) (pins_cover r),node,node,←i,←j,m.transmit]
  exact ⟨fun v => e ▸ f ▸ image_path c v,fun v => travel c v e f⟩

end
end Reach.Poll
