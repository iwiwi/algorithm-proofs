module
public import Planar.SProtector

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout RPeak RAlert
open scoped Classical

namespace Shore
variable (a : Shore) (e : a.D) (u : a.U) (x : a.R)

def pulse := pair (a.d.into (a.tail e)) (a.d.outOf (a.tip e))
def agree := a.d.good (a.points u) (a.choice e u) (a.tail e)
def testing := pair (a.ends u) (Ctx.flag (a.agree e u))
def inspect := pair (a.pulse e) ((Dict.fin a.g).record (a.testing e))
def difference := gap a.line a.price (a.addr x) (a.tail e)
def highest := RPeak.high a.B (a.difference e x) u = peak a.B (a.difference e x)
def flags := a.d.rows.record (fun r => Ctx.flag (a.alarm e u r))

theorem attained : a.highest e u x ↔
    ∀ r ∈ (Index.fin a.g).list, RPeak.high a.B (a.difference e x) r ≤ RPeak.high a.B (a.difference e x) u := by
  let p := a.difference e x
  obtain ⟨upper,k,⟨r,h⟩,best⟩ := RPeak.accurate p a.B u
  have up (s) : RPeak.high a.B p s ≤ peak a.B p := by
    have l := upper _ ⟨s,.inl rfl⟩
    have q := upper _ ⟨s,.inr rfl⟩
    unfold RPeak.high;omega
  change RPeak.high a.B p u = peak a.B p ↔ ∀ r ∈ _, RPeak.high a.B p r ≤ RPeak.high a.B p u
  refine ⟨fun z s _ => z.symm ▸ up s,fun z => Int.le_antisymm (up u) ?_⟩
  apply Int.le_trans _ (z r ((Index.fin a.g).all _))
  unfold RPeak.high;rcases h with rfl|rfl <;> omega

theorem defect_iff :
    defect a.line a.B a.price u (a.tail e) (a.choice e u) ↔ ¬a.agree e u :=
  ⟨fun h p => (a.not_defect ..).mpr p h,
    fun h => Classical.byContradiction fun no => h ((a.not_defect ..).mp no)⟩

theorem at_tail (s : a.V) : Via a.price (a.tail e) s (a.choice e u) ↔
    a.price s (a.tail e) + a.price (a.left u) (a.choice e u) =
      a.price s (a.choice e u) + a.price (a.left u) (a.tail e) := by
  have h : Via a.price (a.tail e) (a.left u) (a.choice e u) := (a.meeting u (a.tail e)).common.1
  unfold Via at *
  omega

end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {e : ∀ i, (a i).D} {x : ∀ i, (a i).R} {v : ∀ i, (a i).V}

structure DartAt (G : Ctx I) (a : I → Shore) (e : ∀ i, (a i).D) : Prop where
  area : G.Coast a
  tail : G.Port a (fun i => (a i).tail (e i))
  tip : G.Port a (fun i => (a i).tip (e i))
  weight : G.Idx (fun i => (a i).weight (e i))

theorem DartAt.pull (b : G.DartAt a e) (h : Access G H f) :
    H.DartAt (fun j => a (f j)) (fun j => e (f j)) :=
  ⟨b.area.pull h,Idx.pull b.tail h,Idx.pull b.tip h,b.weight.pull h⟩

theorem DartAt.pulse (b : G.DartAt a e) :
    G.Paid (fun i => (a i).pulse (e i)) (fun i => (a i).z^9) :=
  (b.area.atlas.into (x:=fun i => (a i).tail (e i)) b.tail).pair
    (b.area.atlas.outOf (x:=fun i => (a i).tip (e i)) b.tip)

structure Pulse (G : Ctx I) (a : I → Shore) (e : ∀ i, (a i).D) : Prop where
  dart : G.DartAt a e
  data : G.Fast (fun i => (a i).pulse (e i))

theorem Pulse.pull (b : G.Pulse a e) (h : Access G H f) :
    H.Pulse (fun j => a (f j)) (fun j => e (f j)) := ⟨b.dart.pull h,b.data.pull h⟩
theorem Pulse.area (b : G.Pulse a e) : G.Coast a := b.dart.area

theorem Pulse.towards (b : G.Pulse a e) (m : G.Port a v) (h : ∀ i, (a i).d.plain (v i)) :
    G.Idx (fun i => (a i).price (v i) ((a i).tail (e i))) :=
  b.area.atlas.family.arrive (x:=fun i => (a i).tail (e i)) (y:=v) b.data.left h m

theorem Pulse.after (b : G.Pulse a e) (m : G.Slot a x) :
    G.Idx (fun i => (a i).weight (e i) + (a i).price ((a i).tip (e i)) ((a i).addr (x i))) :=
  b.dart.weight.add (b.area.atlas.family.depart (x:=fun i => (a i).tip (e i))
    (y:=fun i => (a i).addr (x i)) b.data.right (fun i => (a i).shown _) (b.area.point m))

abbrev InputAt (G : Ctx I) (a : I → Shore) (v : ∀ i, (a i).V) :=
  G.Fast (fun i => (a i).d.into (v i))

theorem Pulse.via (b : G.Pulse a e) (t : G.Source a u)
    (r : G.InputAt a (fun i => (a i).choice (e i) (u i)))
    (m : G.Port a v) (h : ∀ i, v i ∈ (a i).points (u i)) :
    G.Check (fun i => Via (a i).price ((a i).tail (e i)) (v i) ((a i).choice (e i) (u i))) := by
  have z := b.area.left t
  have q i := (a i).plain (u i) _ ((a i).left_mem _)
  have l i := (a i).plain (u i) _ (h i)
  have p := b.area.atlas.family.arrive (x:=fun i => (a i).choice (e i) (u i))
    (y:=fun i => (a i).left (u i)) r q z
  have k := b.area.atlas.family.arrive (x:=fun i => (a i).choice (e i) (u i)) (y:=v) r l m
  exact (Check.eq ((b.towards m l).add p) (k.add (b.towards z q))).same
    (fun i => ((a i).at_tail ..).symm)

theorem Pulse.agreement (b : G.Pulse a e) (t : G.Source a u)
    (r : G.InputAt a (fun i => (a i).choice (e i) (u i))) :
    G.Paid (fun i => flag ((a i).agree (e i) (u i))) (fun i => (a i).z^6) := by
  apply (b.area.points t).bind
  let K := G.extend (fun i => seq (fun x => nat ((a i).d.b.a.v x)) ((a i).points (u i)))
  have h : Access G K id := (Access.refl G).ext
  have z : K.NamesOn a u := ⟨b.area.survey.name,K.here.right⟩
  have q := h.comp z.access
  exact (z.every (fun i v => Via (a i).price ((a i).tail (e i)) v ((a i).choice (e i) (u i)))
    ((b.pull q).via (v:=fun i : Item (A:=fun i => (a i).V) (fun i => (a i).points (u i)) => i.x) (Idx.pull t q) (Fast.pull r q) z.code
      (fun j => j.mem))).weaken (b.area.length u)

theorem Pulse.testing (b : G.Pulse a e) (t : G.Source a u) :
    G.Paid (fun i => (a i).testing (e i) (u i)) (fun i => (a i).z^9) := by
  have w : G.Station a u := ⟨b.area,t⟩
  refine w.ends.pair ?_
  apply (b.area.join t b.dart.tail).bind
  let v i := (a i).choice (e i) (u i)
  let K := G.extend (fun i => nat ((a i).d.b.a.v (v i)))
  have h : Access G K id := (Access.refl G).ext
  have m : K.Port a v := ⟨K.here.right,b.area.survey.name.count _⟩
  apply ((b.area.atlas.pull h).into (x:=v) m).bind
  let B := K.extend (fun i => (a i).d.into (v i))
  have q : Access G B id := h.ext
  exact (b.area.unit.pull q).pad ((b.pull q).agreement (Idx.pull t q) B.here.right) (by decide)

theorem DartAt.inspect (b : G.DartAt a e) :
    G.Paid (fun i => (a i).inspect (e i)) (fun i => (a i).z^11) := by
  apply (b.area.unit.pad b.pulse (by decide : 9 ≤ 11)).bind
  let K := G.extend (fun i => (a i).pulse (e i))
  have h : Access G K id := (Access.refl G).ext
  have r : K.Pulse a e := ⟨b.pull h,K.here.right⟩
  have w := item_access K (A:=fun i => Fin (a i).g) (fun i => (Index.fin (a i).g).list)
    (fun _ x => nat x.val)
  exact (K.here.right.paid _).pair
    (r.area.unit.batch (u:=9) r.area.g r.area.groups (fun i => (a i).testing (e i))
      ((r.pull w).testing (u:=fun i : Item (A:=fun i => Fin (a i).g) (fun i => (Index.fin (a i).g).list) => i.x) r.area.g.hereFin))

end Ctx
end Planar.SCPU
