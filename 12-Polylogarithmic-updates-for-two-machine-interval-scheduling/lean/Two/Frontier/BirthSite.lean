module
public import Two.Frontier.SiteLink

@[expose] public section
namespace Two
open Keys Duo Lamp

def Duo.Marks.Tiny (v : Marks) :=
  v.fronts.size ≤ 1 ∧ v.high.size ≤ 1 ∧ v.middle.size ≤ 1

theorem tagsTiny (P : Int) (f u : Int → Int) (p : Signal) :
    (marksFor P f u p).Tiny :=
  ⟨pulse_le ..,pulse_le ..,pulse_le ..⟩

theorem tagsValid {P : Int} (hp : 0 < P) (f u : Int → Int) (p : Signal) :
    (marksFor P f u p).Valid P :=
  ⟨pulse_ok hp _ _,pulse_ok hp _ _,pulse_ok hp _ _⟩

namespace Face

theorem tiny_plan (P : Int) {l r : Face}
    (h : l.signs.Tiny) (z : r.signs.Tiny) :
    (l.plan P r).keys.asMarks.total ≤ 12 := by
  have up (s t : Keys) (i j : Nat) (u : s.size ≤ i) (v : t.size ≤ j) :
      (s.union t).size ≤ i+j := Nat.le_trans (card_union ..) (Nat.add_le_add u v)
  have sm (s : Keys) (f : Int → Int) (u : s.size ≤ 1) :
      (transmit P f s).size ≤ 1 := Nat.le_trans (transmit_size ..) u
  have a : (l.plan P r).base.keys.size ≤ 2 :=
    up _ _ 1 1 (sm l.signs.fronts r.duo.f h.1) z.1
  have b : (l.plan P r).mid.keys.size ≤ 4 :=
    up _ _ 3 1 (up _ _ 2 1 (up _ _ 1 1 (sm l.signs.high r.duo.f h.2.1) z.2.1)
      (sm l.signs.fronts r.duo.d h.1)) z.1
  let f := fun y => r.val (through P l.duo r.duo y)
  have c : (l.plan P r).endpts.keys.size ≤ 4 :=
    up _ _ 3 1 (up _ _ 2 1 (up _ _ 1 1 (sm l.signs.middle r.val h.2.2) z.2.2)
      (sm l.signs.fronts (fun y => f (r.duo.f y)) h.1)) (sm r.signs.fronts f z.1)
  simp only [Marks.total,Book.asMarks,Shipment.keys]
  omega

end Face

namespace Site

def born (P : Int) (b : Bool) (l r : Face) (p : Signal) : Lamp :=
  ⟨(l.product r).duo,(l.product r).mark,(l.plan P r).keys.asMarks,
    pulse P (l.product r).duo.f (active b p),active b p⟩

def beginSite (P : Int) (b : Bool) (l r pr : Face) (p : Signal) (z : Site) : Site :=
  let x := born P b l r p
  let d := (l.box P r pr).keys
  let k := (wire P r.val l.sent r.sent d z.shadow x).keys
  ⟨x,false,marksFor P x.duo.f (x.light P b) p,
    ⟨d,k⟩,restrictRise P (x.light P b) (z.base.light P b) k⟩

variable {P : Int} {b : Bool} {l r pr : Face} {p : Signal} {z : Site}

theorem beginFits (hp : 0 < P) (h : r.Good P) :
    Fits P l r (beginSite P b l r pr p z) :=
  ⟨rfl,rfl,(h.plan hp l).here,fun _ => rfl⟩

theorem beginWall (hp : 0 < P) (h : r.Good P) (v : z.Good P b) :
    FullWall P l r pr z (beginSite P b l r pr p z) := by
  have e := (h.box hp l pr).here
  let t := beginSite P b l r pr p z
  exact ⟨e,h.shell hp l t e.valid v.shadow,fun _ => id⟩

theorem bornOk (hp : 0 < P) (u : l.Good P) (v : r.Good P) :
    (born P b l r p).Ok P :=
  ⟨(u.product v).core,(u.product v).residual,u.flags hp v (v.plan hp l).here,
    (v.plan hp l).here.valid,pulse_ok hp _ _⟩

theorem begun (hp : 0 < P) (u : l.Good P) (v : r.Good P)
    (w : z.Good P b) (a : l.signs.Tiny) (c : r.signs.Tiny)
    (g : Tags P (l.product r).duo ((born P b l r p).light P b)
      (marksFor P (l.product r).duo.f ((born P b l r p).light P b) p)) :
    Good P b (beginSite P b l r pr p z) := by
  have h := bornOk (b:=b) (p:=p) hp u v
  have q := beginWall (l:=l) (pr:=pr) (p:=p) hp v w
  exact ⟨h,⟨Triple.mark_ok hp h (u.product v).front (u.product v).marked b,g,
    tagsValid hp ..,⟨q.1.valid,q.2.1⟩,Witness.inside q.2.1 _ _⟩,
    fun z => Bool.noConfusion z,fun _ =>
      ⟨pulse_le ..,Face.tiny_plan P a c,tagsTiny ..⟩,fun z => Bool.noConfusion z,
    by intro hb; subst b; rfl,fun _ => pulse_le ..,
    fun _ m => ((mem_keep ..).mp m).1⟩

theorem born_effect (hp : 0 < P) {s : List Job}
    (v : Valid s) (u : admissible P (first P s) p)
    (d : (l.product r).duo = ofJobs P s)
    (w : (l.product r).mark = intended P s (chooseSignal P (first P s) b p)) :
    (born P b l r p).light P b = intended P s p := by
  cases b with
  | false =>
    change (l.product r).mark = _
    exact w
  | true =>
    have t := effect_step hp v u true
    simp only [born,Lamp.light,ite_true,d,w]
    exact t

theorem born_leaf (hp : 0 < P) {s : List Job} (v : Valid s) (n : s.length ≤ 1)
    (d : (l.product r).duo = ofJobs P s) (w : (l.product r).mark = first P s) :
    (born P true l r p).light P true = intended P s p := by
  simp only [born,Lamp.light,ite_true,d,w]
  exact effect_leaf hp v n p

end Site
end Two
