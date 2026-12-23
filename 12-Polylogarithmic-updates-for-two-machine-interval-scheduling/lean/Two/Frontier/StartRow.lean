module
public import Two.Frontier.Canopy

@[expose] public section
namespace Two

theorem Ribbon.Valid.firstSize {H h j n : Nat} {P : Int} {x : Ribbon}
    (v : x.Valid P H h j Agenda.initial)
    (g : Large H) (u : h≤H) (s : x.width 1≤n) :
    (x.face 1).book.weight+(x.face 1).sent.size ≤ amp H 35 2 n := by
  have y := v.small g u (Nat.le_refl 1)
  simp only [show Agenda.initial.len=1 from rfl] at y
  change (x.face 1).book.weight+(x.face 1).sent.size ≤
    amp H 12 0 (amp H 23 2 (x.width 1)) at y
  rw [←amp_stack] at y
  exact Nat.le_trans y (amp_mono _ _ _ s)

namespace Machine
open Cell Orchard Agenda

def seedlings (c : Zone) := (Orchard.plant c).bytes c initial
def firstCost (c : Zone) := c.jobs.length+1

variable {I : Type} {D : Context I} {c : I → Zone}

def Nav.initial (v : Nav 0 D c)
    (x : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).left (c i) Agenda.initial).face 1))
    (y : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).right (c i) Agenda.initial).face 1)) :
    Newborn 0 D (fun i => amp (c i).H 35 2 (firstCost (c i))) (fun i => (c i).P) (fun i => (c i).tag)
      (fun i => ((Orchard.plant (c i)).left (c i) Agenda.initial).face 1)
      (fun i => ((Orchard.plant (c i)).right (c i) Agenda.initial).face 1)
      (fun _ => Face.unit) (fun i => (c i).p) := by
  have q (i : I) := (complete (v.ok i)).crown.loc
  have z (i : I) := (q i).state.charge 1 (Nat.le_refl _) (Nat.le_refl _)
  simp only [width_start] at z
  refine ⟨v.per,fun i => Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (v.ok i).large.two))) (Nat.succ_pos _),v.tag,v.signal,x,y,unitView _ _ v.per.pos,
    fun i => (q i).left.tiny,fun i => (q i).right.tiny,?_,?_⟩
  · exact Budget.le (fun i =>
      (q i).left.firstSize (q i).large (Nat.le_trans (Nat.le_succ _) (q i).len)
        (n:=firstCost (c i)) (by have := z i; unfold firstCost; omega))
  exact Budget.le (fun i =>
      (q i).right.firstSize (q i).large (Nat.le_trans (Nat.le_succ _) (q i).len)
        (n:=firstCost (c i)) (by have := z i; unfold firstCost; omega))

def Nav.firstSite (v : Nav 0 D c) (h : ∀ i, (c i).jobs≠[])
    (x : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).left (c i) Agenda.initial).face 1))
    (y : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).right (c i) Agenda.initial).face 1)) :
    Work 2 D (fun i => firstCost (c i))
      (fun i => atSite (c i).P (c i).tag (Orchard.plant (c i)).head 1) := by
  have m := v.initial x y
  apply Work.spend (δ:=0) (e:=Budget.scale ((Poly.fixed D (100000000^35)).mul (v.large.pow 2)))
  apply m.start (z:=fun _ => Site.unit) (x:=fun i => (Orchard.plant (c i)).head.site 1)
  · intro i
    rw [plant_head,seed,ite_eq_right (h i)]; rfl
  · exact fun i => (complete (v.ok i)).crown.loc.state.good (v.per.pos i) (Nat.le_refl _)
  · simp only [Site.unit_light]
    exact fun _ _ x => x
  exact ((Batch.empty D).adjust (Budget.le m.pos)).eq (fun _ => Site.unit_shadow.symm)

theorem planted {c : Zone} (p : c.jobs≠[]) :
    Agenda.initial.used (Orchard.plant c).head.width=1 := by
  change highest (Orchard.plant c).head.width (0+1)=1
  rw [highest,width_start,ite_eq_right (Nat.ne_of_gt (List.length_pos_iff.mpr p))]

def Nav.assemble (v : Nav 0 D c) (h : ∀ i, (c i).jobs≠[])
    (x : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).left (c i) Agenda.initial).face 1))
    (y : PublicView 0 D (fun i => (c i).P) (fun i => ((Orchard.plant (c i)).right (c i) Agenda.initial).face 1))
    (r : Fast 0 D (fun i => (Orchard.plant (c i)).rest (c i) Agenda.initial)) :
    Work 2 D (fun i => firstCost (c i)) (fun i => seedlings (c i)) := by
  have j := v.firstSite h x y
  have g := (unitSite (δ:=2) D (fun i => (c i).P) (fun i => (c i).tag)).both (Fast.nil D)
  apply ((((Word.int _ 1).read.weaken j.pos).both (j.both (g.weaken j.pos))).both
    ((r.raiseTo 2).weaken j.pos)).eq
  intro i
  have z := (complete (v.ok i)).crown.loc.state.unit
  rw [seedlings,Orchard.store,bundle,Deck.header,row,planted (h i),ite_eq_right (by decide : 1≠0),
    rack,rack,atSite,atSite,z]
  rfl

end Machine
end Two
