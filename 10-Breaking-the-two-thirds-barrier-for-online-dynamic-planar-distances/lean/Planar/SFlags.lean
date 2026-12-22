module
public import Planar.SPulse

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout RAlert
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {e : ∀ i, (a i).D} {x : ∀ i, (a i).R} {v : ∀ i, (a i).V}

structure Inspector (G : Ctx I) (a : I → Shore) (e : ∀ i, (a i).D) : Prop where
  dart : G.DartAt a e
  data : G.Fast (fun i => (a i).inspect (e i))

theorem Inspector.pull (b : G.Inspector a e) (h : Access G H f) :
    H.Inspector (fun j => a (f j)) (fun j => e (f j)) := ⟨b.dart.pull h,b.data.pull h⟩

theorem Inspector.area (b : G.Inspector a e) : G.Coast a := b.dart.area

theorem Inspector.pulse (b : G.Inspector a e) : G.Pulse a e := ⟨b.dart,b.data.left⟩

theorem Inspector.test (b : G.Inspector a e) (r : G.Source a u) :
    G.Fast (fun i => (a i).testing (e i) (u i)) :=
  (b.data.right.get r).same (fun i => (Dict.fin (a i).g).read _ _)

theorem Inspector.ends (b : G.Inspector a e) (r : G.Source a u) : G.Ends a u :=
  ⟨⟨b.area,r⟩,(b.test r).left⟩

theorem Inspector.agree (b : G.Inspector a e) (r : G.Source a u) :
    G.Check (fun i => (a i).agree (e i) (u i)) := (b.test r).right

theorem Inspector.left (b : G.Inspector a e) (r : G.Source a u) :
    G.Idx (fun i => (a i).price ((a i).left (u i)) ((a i).tail (e i))) :=
  b.pulse.towards (b.area.left r) (fun i => (a i).plain _ _ ((a i).left_mem _))

theorem Inspector.right (b : G.Inspector a e) (r : G.Source a u) :
    G.Idx (fun i => (a i).price ((a i).right (u i)) ((a i).tail (e i))) :=
  b.pulse.towards (b.area.right r) (fun i => (a i).plain _ _ ((a i).right_mem _))

theorem Inspector.less (b : G.Inspector a e) (r : G.Source a u) (m : G.Slot a x) :
    G.Num (fun i => (a i).difference (e i) (x i) ((a i).B.lo (u i))) :=
  ((b.ends r).left m).int.sub (b.left r).int

theorem Inspector.more (b : G.Inspector a e) (r : G.Source a u) (m : G.Slot a x) :
    G.Num (fun i => (a i).difference (e i) (x i) ((a i).B.hi (u i))) :=
  ((b.ends r).right m).int.sub (b.right r).int

theorem Inspector.high (b : G.Inspector a e) (r : G.Source a u) (m : G.Slot a x) :
    G.Num (fun i => RPeak.high (a i).B ((a i).difference (e i) (x i)) (u i)) :=
  (b.less r m).max (b.more r m)

theorem Inspector.highest (b : G.Inspector a e) (r : G.Source a u) (m : G.Slot a x) :
    G.Paid (fun i => flag ((a i).highest (e i) (u i) (x i))) (fun i => (a i).z^2) := by
  apply (b.area.g.fin.weaken b.area.groups).bind
  let n i := (a i).g
  let K := G.extend (fun i => seq (fun x => nat x.val) (Index.fin (n i)).list)
  have h : Access G K id := (Access.refl G).ext
  have l : K.Domain (fun i => Dict.fin (n i)) :=
    ⟨⟨_,b.area.g.2,fun _ y => Nat.le_of_lt y.isLt⟩,K.here.right⟩
  let p i (t : Fin (n i)) := RPeak.high (a i).B ((a i).difference (e i) (x i)) t ≤
    RPeak.high (a i).B ((a i).difference (e i) (x i)) (u i)
  have g := h.comp l.access
  have j := (b.pull g).high (u:=fun i : Item (fun i => (Dict.fin (n i)).xs) => i.x)
    l.code (Idx.pull m g)
  have y : (K.each (fun i => Dict.fin (n i))).Check (fun j => p j.i j.x) :=
    (j.le ((b.high r m).pull g)).check (by intro i;exact decide_eq_true_iff)
  refine ((l.every p y).weaken ((b.area.groups.pull h).shrink
    (fun i => Nat.le_of_eq (Index.fin (n i)).length))).same ?_
  intro i
  exact congrArg flag (propext ((a i).attained _ _ _).symm)

theorem Inspector.alarm (b : G.Inspector a e) (r : G.Source a u) (m : G.Slot a x) :
    G.Paid (fun i => flag ((a i).alarm (e i) (u i) (x i))) (fun i => (a i).z^2) := by
  apply (b.highest r m).finish
  let K := G.extend (fun i => flag ((a i).highest (e i) (u i) (x i)))
  have h : Access G K id := (Access.refl G).ext
  have z : K.Check (fun i => (a i).highest (e i) (u i) (x i)) := K.here.right
  have l := Check.eq ((b.ends r).left m) ((b.left r).add (b.pulse.after m))
  have y := Check.eq ((b.ends r).right m) ((b.right r).add (b.pulse.after m))
  have w := ((b.less r m).eq (b.more r m)).check (fun _ => decide_eq_true_iff)
  have a₂ := (b.agree r).neg.same (fun i => ((a i).defect_iff ..).symm)
  exact (l.pull h).or ((y.pull h).or ((z.and (w.neg.pull h)).or (a₂.pull h)))

theorem Inspector.flags (b : G.Inspector a e) (r : G.Source a u) :
    G.Paid (fun i => (a i).flags (e i) (u i)) (fun i => (a i).z^11) := by
  have l := b.area.rows.rows
  exact b.area.unit.times (u:=2) (v:=9) b.area.count l (fun i x => flag ((a i).alarm (e i) (u i) x))
    ((b.pull l.access).alarm (Idx.pull r l.access) (x:=Item.x) l.code)

theorem Coast.flags (_ : G.Coast a)
    (p : G.Fast (fun i => (a i).flags (e i) (u i))) :
    G.Checks a (fun i => (a i).alarm (e i) (u i)) := by
  intro J H f x h m
  exact ((p.pull h).get m).same (fun j => (a (f j)).d.rows.read _ _)

end Planar.SCPU.Ctx
