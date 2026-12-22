module

public import RangeMode.AgTreeTable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Rule Bulk Digits

def beginCell (P : Product) (x : Nat) : Cursor := ⟨P.depth,P.s,x,0,1,0,0,false,0⟩

namespace Cursor

def lengthAt (q : Cursor) (P : Product) := P.depth-q.t
def cut (q : Cursor) (P : Product) := privateCount P.m*q.pWidth P

def down (q : Cursor) (P : Product) (s o u : Nat) : Cursor :=
  ⟨q.t-1,s,o,q.code+q.stride*u,q.stride*count P.m,0,0,false,0⟩

def viaP (q : Cursor) (P : Product) : Cursor :=
  q.down P q.s (q.off%q.pWidth P) (q.off/q.pWidth P)

def viaS (q : Cursor) (P : Product) : Cursor :=
  q.down P (q.s-1) ((q.off-q.cut P)%q.sWidth P)
    (privateCount P.m+(q.off-q.cut P)/q.sWidth P)

def follow (q : Cursor) (P : Product) :=
  if q.s=0 then q else if q.off<q.cut P then q.viaP P else q.viaS P

def chase (q : Cursor) (P : Product) : Nat → Cursor
  | 0 => q
  | k+1 => (q.chase P k).follow P

def look (q : Cursor) (P : Product) (X Y : Matrix) :=
  materialize P.m P.r P.c P.z q.t q.s ((left P.m).chain (q.lengthAt P) q.code X)
    ((right P.m).chain (q.lengthAt P) q.code Y) q.off

structure Inside (q : Cursor) (P : Product) : Prop where
  t : q.t≤P.depth
  s : q.s≤P.depth
  off : q.off<full P.m P.r P.c q.t q.s
  code : q.code<q.stride
  stride : q.stride=count P.m^q.lengthAt P

variable {P : Product} {q : Cursor}

theorem Inside.positive (h : q.Inside P) (hs : q.s≠0) : 0<q.t := by
  have hi := h.off
  cases he : q.t with
  | zero =>
    rw [he,← Nat.sub_add_cancel (Nat.pos_of_ne_zero hs),full] at hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ j => exact Nat.succ_pos _

theorem Inside.sum (h : q.Inside P) (hs : q.s≠0) :
    q.off<q.cut P+Rule.common P.m*q.sWidth P := by
  have hi := h.off
  rw [← Nat.sub_add_cancel (h.positive hs),← Nat.sub_add_cancel (Nat.pos_of_ne_zero hs),full,
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)] at hi
  exact hi

theorem Inside.next (h : q.Inside P) (ht : 0<q.t)
    {s o u : Nat} (hs : s≤q.s) (ho : o<full P.m P.r P.c (q.t-1) s) (hu : u<count P.m) :
    (q.down P s o u).Inside P := by
  refine ⟨Nat.le_trans (Nat.sub_le ..) h.t,Nat.le_trans hs h.s,ho,?_,?_⟩
  · change q.code+q.stride*u<q.stride*count P.m
    rw [Nat.add_comm,Nat.mul_comm q.stride u,Nat.mul_comm q.stride]
    exact pair_lt hu h.code
  change q.stride*count P.m = count P.m^(P.depth-(q.t-1))
  rw [h.stride,show P.depth-(q.t-1)=q.lengthAt P+1 by have := h.t; unfold lengthAt; omega,
    Nat.pow_succ]

theorem Inside.follow (h : q.Inside P) : (q.follow P).Inside P := by
  rw [Cursor.follow]
  split
  · exact h
  rename_i hs
  split
  · rename_i hp
    have hw : 0<q.pWidth P := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
    exact h.next (h.positive hs) (Nat.le_refl _) (Nat.mod_lt _ hw)
      (Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hw).mpr hp) (Nat.le_add_right ..))
  rename_i hp
  have hv : q.off-q.cut P<Rule.common P.m*q.sWidth P := by have := h.sum hs; omega
  have hw : 0<q.sWidth P := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hv)
  exact h.next (h.positive hs) (Nat.sub_le ..) (Nat.mod_lt _ hw)
    (Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul hw).mpr hv) _)

end Cursor

end RangeMode.AG
