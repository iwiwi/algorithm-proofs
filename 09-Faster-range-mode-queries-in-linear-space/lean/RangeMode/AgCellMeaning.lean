module

public import RangeMode.AgLocateProduct

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Rule Bulk Digits

namespace Cursor

variable {P : Product} {q : Cursor}

theorem Inside.form (h : q.Inside P) (ht : 0<q.t) (T : Tile) (hM : T.M=count P.m)
    (X : Matrix) (s o u : Nat) (hu : u<count P.m) :
    T.chain ((q.down P s o u).lengthAt P) (q.down P s o u).code X =
      T.step u (T.chain (q.lengthAt P) q.code X) := by
  have he : (q.down P s o u).lengthAt P=q.lengthAt P+1 := by
    have := h.t; simp only [lengthAt,down]; omega
  have hp : q.code/T.M^q.lengthAt P=0 := by rw [hM,←h.stride]; exact Nat.div_eq_of_lt h.code
  have hr : 0<q.stride := Nat.zero_lt_of_lt h.code
  have hl : (q.down P s o u).code/T.M^q.lengthAt P = u := by
    rw [hM,←h.stride,down,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt h.code,Nat.zero_add]
  have hx : T.chain (q.lengthAt P) (q.down P s o u).code X=T.chain (q.lengthAt P) q.code X := by
    rw [←T.chain_low (q.lengthAt P) (q.down P s o u).code X,hM,←h.stride,down,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.code]
  rw [he,Tile.split_chain,hx,hl,Tile.chain,Tile.chain,Nat.mod_eq_of_lt (hM ▸ hu)]

theorem Inside.meaning (h : q.Inside P) (X Y : Matrix) :
    (q.follow P).look P X Y=q.look P X Y := by
  rw [Cursor.follow]
  split
  · rfl
  rename_i hs
  have ht := h.positive hs
  have he : q.look P X Y =
      if q.off<q.cut P then materialize P.m P.r P.c P.z (q.t-1) q.s
        (PL P.m ((left P.m).chain (q.lengthAt P) q.code X) (q.off/q.pWidth P))
        (PR P.m ((right P.m).chain (q.lengthAt P) q.code Y) (q.off/q.pWidth P))
          (q.off%q.pWidth P)
      else materialize P.m P.r P.c P.z (q.t-1) (q.s-1)
        (SL P.m ((left P.m).chain (q.lengthAt P) q.code X) ((q.off-q.cut P)/q.sWidth P))
        (SR P.m ((right P.m).chain (q.lengthAt P) q.code Y) ((q.off-q.cut P)/q.sWidth P))
          ((q.off-q.cut P)%q.sWidth P) := by
    rw [look,← Nat.sub_add_cancel ht,← Nat.sub_add_cancel (Nat.pos_of_ne_zero hs),
        materialize,Thin.append,pack,pack,Nat.sub_add_cancel ht,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)]
    rfl
  rw [he]
  split
  · rename_i hp
    have hw : 0<q.pWidth P := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
    have hu : q.off/q.pWidth P<privateCount P.m := (Nat.div_lt_iff_lt_mul hw).mpr hp
    have hv : q.off/q.pWidth P<count P.m := Nat.lt_of_lt_of_le hu (Nat.le_add_right ..)
    rw [look,viaP,h.form ht _ rfl X _ _ _ hv,h.form ht _ rfl Y _ _ _ hv,left_private hu,
      right_private hu]
    rfl
  rename_i hp
  have hu : q.off-q.cut P<Rule.common P.m*q.sWidth P := by have := h.sum hs; omega
  have hw : 0<q.sWidth P := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu)
  have hv : privateCount P.m+(q.off-q.cut P)/q.sWidth P<count P.m :=
    Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hw).mpr hu) _
  rw [look,viaS,h.form ht _ rfl X _ _ _ hv,h.form ht _ rfl Y _ _ _ hv,left_shared,right_shared]
  rfl

end Cursor

namespace Cursor
variable {P : Product} {q : Cursor}

theorem Inside.path (h : q.Inside P) (u : Nat) : (q.chase P u).Inside P := by
  induction u with
  | zero => exact h
  | succ u ih => exact ih.follow

theorem Inside.preserve (h : q.Inside P) (X Y : Matrix) (u : Nat) :
    (q.chase P u).look P X Y=q.look P X Y := by
  induction u with
  | zero => rfl
  | succ u ih => exact ((h.path u).meaning X Y).trans ih

theorem progress (q : Cursor) (P : Product) (u : Nat) :
    (q.chase P u).s=0 ∨ (q.chase P u).t=q.t-u := by
  induction u with
  | zero => exact Or.inr rfl
  | succ u ih =>
    rw [chase,follow]
    split
    · exact Or.inl (by assumption)
    rename_i h
    have he := ih.resolve_left h
    split <;> exact Or.inr (show (q.chase P u).t-1=q.t-(u+1) by omega)

theorem Inside.ended (h : q.Inside P) : (q.chase P P.depth).s=0 := by
  by_cases hs : (q.chase P P.depth).s=0
  · exact hs
  have := (progress q P P.depth).resolve_left hs
  have := (h.path P.depth).positive hs
  have := h.t; omega

end Cursor

def location (a : Band.Params) (x : Nat) := (beginCell a.H x).chase a.H a.H.depth

theorem begin_valid {a : Band.Params} {x : Nat} (hx : x<a.H.table) :
    (beginCell a.H x).Inside a.H :=
  ⟨Nat.le_refl _,shared_small a,hx,show 0<1 by decide,by simp [beginCell,Cursor.lengthAt]⟩

theorem location_valid {a : Band.Params} {x : Nat} (hx : x<a.H.table) :
    (location a x).Inside a.H := (begin_valid hx).path _

theorem location_value {a : Band.Params} {x : Nat} (hx : x<a.H.table) (X Y : Matrix) :
    let q := location a x
    materialize a.H.m a.H.r a.H.c a.H.z a.H.depth a.H.s X Y x =
      RangeMode.entry (2^q.t*a.H.z) ((left a.H.m).chain (q.lengthAt a.H) q.code X)
        ((right a.H.m).chain (q.lengthAt a.H) q.code Y)
        (q.off/wideAt a q.t) (q.off%wideAt a q.t) := by
  have he := (begin_valid hx).preserve X Y a.H.depth
  have hs : (location a x).s=0 := (begin_valid hx).ended
  change (location a x).look a.H X Y = _ at he
  rw [Cursor.look,hs,materialize,pack] at he
  conv at he => rhs; simp only [Cursor.look,beginCell,Cursor.lengthAt,Nat.sub_self,Tile.chain]
  exact he.symm

end RangeMode.AG
