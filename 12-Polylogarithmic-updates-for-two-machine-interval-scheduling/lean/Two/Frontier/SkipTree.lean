module
public import Two.Frontier.Storage

@[expose] public section
namespace Two

theorem Machine.rackEq {f g : Nat → Machine.Cell} {n : Nat} (v : ∀ i, i≤n → f i=g i) :
    rack f n=rack g n := by
  induction n with
  | zero => rw [rack,rack,v _ (Nat.le_refl _)]
  | succ n ih => rw [rack,rack,v _ (Nat.le_refl _),ih (fun i h => v _ (by omega))]

namespace Walk
open Machine Orchard Agenda Cell
variable {a : Walk} {f : Orchard} {x : Deck} {t : Token}

theorem Valid.count (v : a.Valid f) : a.e.used (a.next f).head.width =
    if a.volume f=0 then a.d.used f.head.width else a.e.len := by
  rw [v.renew,v.tick.count]; rfl

theorem Valid.header (v : a.Valid f) (z : a.volume f=0) :
    (a.next f).head.header a.dst.P a.dst.tag a.e=f.head.header a.src.P a.src.tag a.d := by
  rw [Deck.header,Deck.header,row,row,v.count,ite_eq_left z]
  congr 1
  apply rackEq
  intro i h
  have u : i≤a.k := Nat.le_trans h ((billable ..).mp z).2
  rw [atSite,top,send,Transition.send,vol,ite_eq_left z,Transition.skip]
  simp only [keep,prior,ite_eq_left u]
  rfl

theorem Valid.pins (v : a.Valid (leaf x t)) (z : a.volume (leaf x t)=0) :
    Machine.pins a.e (a.token t)=Machine.pins a.d t := by
  have y := v.good
  rw [Good] at y
  have e := y.2.2.2.2
  have q : a.d.arrive t.width a.k a.w.mass=0 := by rw [e]; exact z
  have p := (billable ..).mp q
  have j : a.w.n=0 := by have := a.w.low; rw [p.1] at this; exact Nat.eq_zero_of_le_zero this
  rw [Machine.pins,Machine.pins,show (a.token t).width=a.d.renew t.width a.k a.w.mass from rfl,
    v.tick.count,ite_eq_left q]
  apply rackEq
  intro i h
  have u := Nat.le_trans h p.2
  simp only [Machine.pin,token,Token.edit,ite_eq_left u,ite_eq_left j]

theorem Valid.unchanged (v : a.Valid f) (z : a.volume f=0) :
    (a.next f).bytes a.dst a.e=f.bytes a.src a.d := by
  induction f generalizing a with
  | leaf x t =>
    have s := v.header z
    have y := v.count
    rw [ite_eq_left z,next_leaf] at y
    rw [next_leaf] at s
    rw [next_leaf,bytes,bytes,bundle,bundle,v.pins z]
    simp only [head] at s y
    rw [s,y]
  | node x l r il ir =>
    have q := v.good
    rw [Good] at q
    have u := q.2.1
    have s := v.header z
    have y := v.count
    rw [ite_eq_left z,next_node] at y
    rw [next_node] at s
    have hl : (a.kid false).Valid l := v.kid u false
    have hr : (a.kid true).Valid r := v.kid u true
    have g : ((a.kid false).next l).bytes (a.dst.kid false) a.e =
        l.bytes (a.src.kid false) a.d := il hl (v.zero u z false)
    have k : ((a.kid true).next r).bytes (a.dst.kid true) a.e =
        r.bytes (a.src.kid true) a.d := ir hr (v.zero u z true)
    rw [next_node,bytes,bytes,bundle,bundle,g,k]
    simp only [head] at s y
    rw [s,y]

end Walk
end Two
