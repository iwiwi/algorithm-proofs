module
public import Two.Frontier.Vacancy

@[expose] public section
namespace Two
open Keys Duo Agenda

def Site.Correct (P : Int) (b : Bool) (l r : Face) (p : Signal) :=
  let x := born P b l r p
  Tags P x.duo (x.light P b) (marksFor P x.duo.f (x.light P b) p)

theorem Site.correct {P : Int} {b : Bool} {l r : Face} {p : Signal} {s : List Job}
    (hp : 0<P) (v : Valid s) (d : (l.product r).duo = ofJobs P s)
    (e : (born P b l r p).light P b = intended P s p) : Site.Correct P b l r p := by
  change Tags P (l.product r).duo ((born P b l r p).light P b)
    (marksFor P (l.product r).duo.f ((born P b l r p).light P b) p)
  rw [e,d]
  exact initial_tags hp v p

def Deck.initial (P : Int) (b : Bool) (l r : Ribbon) (p : Signal) (n : Nat) : Deck :=
  ⟨fun i => if i=0 then Site.unit
    else Site.beginSite P b (l.face 1) (r.face 1) Face.unit p Site.unit,
    fun i => if i=1 then n else 0,fun _ => 0,fun _ => 0⟩

namespace Deck
variable {P : Int} {b : Bool} {l r : Ribbon} {p : Signal} {n H h j : Nat}

theorem genesis (hp : 0<P) (a : l.Valid P H h j Agenda.initial)
    (c : r.Valid P H h j Agenda.initial)
    (z : l.width 1+r.width 1 ≤ n) (pos : 0<n)
    (v : Site.Correct P b (l.face 1) (r.face 1) p) :
    (initial P b l r p n).State P b H Agenda.initial l r := by
  let x := initial P b l r p n
  let s := x.atRank l r 1
  have o : s.older=Site.unit := rfl
  have u : s.prior=Face.unit := c.unit
  have q := a.ok 1 (Nat.le_refl _)
  have w := c.ok 1 (Nat.le_refl _)
  have d := Site.initial hp b
  have e : s.site = Site.beginSite P b s.left s.right s.prior p s.older := by rw [u]; rfl
  have own : s.site.Good P b := Site.begun hp q w d a.tiny c.tiny v
  have i : Site.Fits P s.left s.right s.site := Site.beginFits hp w
  have f : Site.FullWall P s.left s.right s.prior s.older s.site := by
    rw [e]; exact Site.beginWall hp w d
  have t : s.Ready P b := ⟨own,i,f.wall⟩
  have y : Site.Fits P (l.face 0) s.prior s.older := by rw [a.unit,u,o]; exact Site.unit_fit _
  have peer := f.peer hp q w (a.ok 0 (by decide)) (c.ok 0 (by decide))
    (a.link _ (Nat.le_refl 1) (Nat.le_refl _)) (c.link _ (Nat.le_refl 1) (Nat.le_refl _))
    i y own d (Site.unit_above hp own) rfl Site.unit_shadow (by rw [e]; exact fun _ => id)
  have b₀ (m : Nat) (g : 1 ≤ m) (r : m ≤ Agenda.initial.len) : m=1 :=
    Nat.le_antisymm r g
  have a₀ := a.rest (Nat.le_refl 1) (Nat.le_refl _) (Agenda.initial.endTail _)
  have c₀ := c.rest (Nat.le_refl 1) (Nat.le_refl _) (Agenda.initial.endTail _)
  have w₀ := Agenda.initial.gone x.width
  have y₀ := Agenda.initial.endTail x.width
  change Agenda.initial.age x.width 1 = 0 at w₀
  change Agenda.initial.after x.width 1 = 0 at y₀
  change State P b H Agenda.initial l r x
  refine ⟨rfl,fun m g h => b₀ m g h ▸ z,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ g h => False.elim (Nat.not_lt_of_le h g),?_⟩
  · intro m g h; rw [b₀ m g h]; exact t
  · intro m g h; rw [b₀ m g h]; exact peer
  · intro m g h; exact False.elim (Nat.not_lt_of_le h g)
  · intro m g h; exact False.elim (Nat.not_lt_of_le h g)
  · intro m g h; rw [b₀ m g h]
    have h := Nat.mul_le_mul_left H (Nat.le_trans (Lamp.spill_le _) (own.cold rfl).1)
    rw [Nat.mul_one] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · intro m g h; rw [b₀ m g h,exposure,y₀,w₀,a₀,c₀]
    simp only [amp,Nat.mul_zero,Nat.add_zero]
    exact Station.Account.born hp t w e
  · intro m g h _; rw [b₀ m g h]; exact ⟨rfl,rfl,rfl⟩
  · intro m g h r
    rw [b₀ m g h,span,y₀,Nat.add_zero] at r
    exact False.elim (Nat.ne_of_gt pos r)
  · intro m g h
    rw [b₀ m g h,after,show Agenda.initial.len=1 from rfl,portion_self,Nat.zero_div]
    exact (Station.Account.born hp t w e).none _
  · intro m g h
    rw [b₀ m g h]
    exact Nat.le_of_eq (Witness.clean P _ _ _)

end Deck
end Two
