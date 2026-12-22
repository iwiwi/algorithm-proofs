module
public import Reach.RootCircles

@[expose] public section

/-! Turn at the mate for tree darts and at the dart itself for returns. Save the resulting ordered endpoint pairs by unique address. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

def invol (A : State) (z : Call) :=
  if (decide (par A z.1 = z.2) || decide (par A z.2 = z.1)) then (z.2,z.1) else z

def addr (z : Call) := pair z.1 z.2
def change (A : State) (h : Call → Call) (z : Call) := (addr z,h (invol A z))
def rotations (A : State) (E : Wave.Arcs) (h : Call → Call) :=
  table ((E.filter proper).map (change A h))

theorem saved {z : Call} (m : plain E z.1 z.2) (A : State) (h : Call → Call) :
    (rotations A E h).get (addr z) = some (h (invol A z)) := by
  apply table_unique
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨p,_,q⟩
    have k : addr p = addr z := congrArg Prod.fst q
    have t : p=z := Prod.ext (pair_inj k).1 (pair_inj k).2
    subst p
    exact congrArg Prod.snd q
  rintro rfl
  exact ⟨z,proper_iff.mpr m,rfl⟩

theorem invol_pin {k : Rank} (t : Tour A E r k) (i : Pin A E r) :
    invol A i.val = (Pin.pull t i).val := by
  have a := i.property
  have n := a.2.2.2
  have b : i.active ↔ par A i.val.1 = i.val.2 ∨ par A i.val.2 = i.val.1 :=
    ⟨fun p => p.elim (fun x => .inr x.2.1) (fun x => .inl x.2.1),
      fun p => p.elim (fun x => .inr ⟨a.1.last,x,Ne.symm n⟩) (fun x => .inl ⟨a.2.1.last,x,n⟩)⟩
  by_cases p : i.active
  · rw [Pin.on t p,invol,ite_eq_left (by simpa only [Bool.or_eq_true,decide_eq_true_eq] using b.mp p)]
    rfl
  rw [Pin.off t p,invol,ite_eq_right (by simpa only [Bool.or_eq_true,decide_eq_true_eq] using mt b.mpr p)]

def presentDrawing {G : Rel Nat} (T : Tree Call) (d : Drawing G) :=
  ∀ i : d.X, T.get (addr (d.p i,d.p (d.s.t i))) =
    some (d.p (d.s.r i),d.p (d.s.t (d.s.r i)))

theorem Second.draw {B : State} {H : Wave.Arcs} (t : Second A E B H)
    (p : allowed (plain E)) (m : t.Sorted) (u : Root A r)
    {h : Call → Call} (v : Routes A E r (times A E B) h) (i : Pin A E r) :
    ∃ d : Drawing (localG A E r), presentDrawing (rotations A E h) d := by
  obtain ⟨π,l⟩ := Classical.axiomOfChoice v
  have n := fun a => (l a).2
  have q := t.g.timed B
  let b := t.contour q u
  let C := Pin.canvas b (Chords.next_inj (Pin.inject b) n) (Chords.next_linear (Pin.inject b) n)
  refine ⟨C.certified t.g i (t.planar p q m u n),?_⟩
  change ∀ j : Pin A E r, (rotations A E h).get (addr j.val) = some (π (Pin.pull b j)).val
  intro j
  rw [saved j.property.2.2,invol_pin b j,(l _).1]

end

end Reach.DF
