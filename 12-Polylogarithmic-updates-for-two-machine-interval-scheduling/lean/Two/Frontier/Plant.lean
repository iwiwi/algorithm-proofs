module
public import Two.Frontier.Orchard

@[expose] public section
namespace Two.Orchard
open Agenda

def seed (c : Zone) (l r : Ribbon) :=
  if c.jobs=[] then Deck.empty else Deck.initial c.P c.tag l r c.p c.jobs.length

def grain (c : Zone) :=
  if c.jobs=[] then Token.blank else Token.initial c.P c.jobs c.jobs.length

def rootLeaf (c : Zone) : Orchard :=
  leaf (seed c ((grain c).tape c.P initial) Ribbon.nil) (grain c)

def rootNode (c : Zone) (l r : Orchard) : Orchard :=
  node (seed c (l.showTo (c.kid false)) (r.showTo (c.kid true))) l r

def grow (c : Zone) : Nat → Orchard
  | 0 => rootLeaf c
  | h+1 => rootNode c (grow (c.kid false) h) (grow (c.kid true) h)

def plant (c : Zone) := grow c c.h

variable {c : Zone} {f : Orchard} {l r : Ribbon}

theorem plant_leaf (h : c.h=0) : plant c=rootLeaf c := by rw [plant,h,grow]

theorem plant_node (h : 0<c.h) :
    plant c=rootNode c (plant (c.kid false)) (plant (c.kid true)) := by
  unfold plant
  conv => lhs; arg 2; rw [←Nat.sub_add_cancel h]
  rw [grow]
  rfl

theorem plant_head (c : Zone) :
    (plant c).head=seed c ((plant c).left c initial) ((plant c).right c initial) := by
  by_cases e : c.h=0
  · rw [plant_leaf e]; rfl
  rw [plant_node (Nat.pos_of_ne_zero e)]; rfl

theorem seed_width (c : Zone) (l r : Ribbon) : (seed c l r).width 1=c.jobs.length := by
  rw [seed]
  split
  next e => rw [e]; rfl
  rfl

theorem width_start (c : Zone) : (plant c).head.width 1=c.jobs.length := by
  rw [plant_head,seed_width]

theorem blank (h : c.jobs=[]) : (plant c).showTo c=Ribbon.nil := by
  rw [showTo,plant_head,seed,ite_eq_left h,Deck.blank]

theorem grain_ready (v : c.Ok) :
    (grain c).Live c.P c.H initial c.jobs ∧ (grain c).Small initial ∧
    (grain c).width=(rootLeaf c).head.width := by
  unfold rootLeaf seed grain
  split
  next e =>
    rw [e]
    exact ⟨Token.vacant ..,fun _ _ => Nat.zero_le _,rfl⟩
  next e =>
    exact ⟨Token.begin v.pos _ (List.length_pos_iff.mpr e),Token.Small.init _ _ _,rfl⟩

theorem seed_crown (v : c.Ok)
    (a : f.head=seed c (f.left c initial) (f.right c initial))
    (x : (f.left c initial).Valid c.P c.H c.depth c.rank initial)
    (y : (f.right c initial).Valid c.P c.H c.depth c.rank initial)
    (z : (f.left c initial).width 1+(f.right c initial).width 1≤c.jobs.length)
    (o : c.jobs=[] → f.left c initial=Ribbon.nil ∧ f.right c initial=Ribbon.nil)
    (u : Combine c ((f.left c initial).last initial) ((f.right c initial).last initial)) :
    f.Crown c initial := by
  have l := v.large
  have g := startup l
  have none : clean c.P Option.none := ⟨Int.le_refl _,v.pos⟩
  refine ⟨⟨v.pos,l,v.limit,g,x,y,?_⟩,?_,?_,?_⟩
  · rw [a,seed]
    split
    next b =>
      rw [(o b).1,(o b).2]
      exact Deck.vacant v.pos ..
    next b =>
      exact Deck.genesis v.pos x y z (List.length_pos_iff.mpr b) (u.correct v)
  · intro i _
    rw [a,seed]
    split
    · exact none
    simp only [Deck.initial]
    split
    · exact none
    change clean c.P (active c.tag c.p)
    unfold active
    split
    · exact v.mark
    exact none
  · rw [here,showTo,a,seed]
    split
    next b => rw [Deck.blank]; exact Accurate.unit v b
    exact u

  · rw [a,seed]
    split
    · simp only [Deck.empty,Agenda.plainZero,Nat.lt_irrefl,false_implies]
    intro _
    rw [←u.1]
    rfl

theorem complete (v : c.Ok) : (plant c).Good c initial := by
  induction c using (measure Zone.h).wf.induction with
  | h c ih =>
    by_cases e : c.h=0
    · rw [plant_leaf e,rootLeaf,Good]
      have a := grain_ready v
      refine ⟨?_,e,a⟩
      have k := Zone.bottom e
      have u := a.1.valid v.pos v.large v.legal.valid (v.leaf e)
      apply seed_crown (f:=rootLeaf c) v rfl _ (Ribbon.vacant v.pos ..) _ _ (Combine.leaf v e a.1)
      · rw [k.2.1,k.2.2]; exact u
      · change (grain c).width 1+0≤_
        rw [a.2.2,rootLeaf,head,seed_width]
        exact Nat.le_refl _
      intro h
      simp only [rootLeaf,left,grain,ite_eq_left h,right,Token.clean,and_self]
    have h := Nat.pos_of_ne_zero e
    have atKid (b : Bool) := ih (c.kid b)
      (show (c.kid b).h<c.h from by have := Zone.height h b; omega) (v.child h b)
    have l := (atKid false).crown
    have r := (atKid true).crown
    rw [plant_node h,rootNode,Good]
    refine ⟨?_,h,atKid false,atKid true⟩
    apply seed_crown (f:=rootNode c (plant (c.kid false)) (plant (c.kid true))) v rfl (l.below h) (r.below h) _ _ (Accurate.join v h l.exact r.exact)
    · simp only [rootNode,left,right,showTo,Deck.ribbon,width_start]
      rw [Zone.split h,List.length_append,Nat.add_comm]
      exact Nat.le_refl _
    · intro g
      rw [Zone.split h,List.append_eq_nil_iff] at g
      exact ⟨blank g.2,blank g.1⟩

end Two.Orchard
