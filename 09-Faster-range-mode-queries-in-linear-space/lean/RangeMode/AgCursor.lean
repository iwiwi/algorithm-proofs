module

public import RangeMode.AgSegments

@[expose] public section

namespace RangeMode.AG
open Thin Rule Bulk Digits

structure Cursor where
  t : Nat
  s : Nat
  off : Nat
  code : Nat
  stride : Nat
  i : Nat
  j : Nat
  neg : Bool
  rank : Nat

def root (P : Product) (i j : Nat) : Cursor := ⟨P.depth,P.s,0,0,1,i,j,false,0⟩

namespace Cursor

def putRank (q : Cursor) (r : Nat) : Cursor := {q with rank:=r}

def pCount (q : Cursor) := leaves (q.t-1) q.s
def sCount (q : Cursor) := leaves (q.t-1) (q.s-1)
def pWidth (q : Cursor) (P : Product) := full P.m P.r P.c (q.t-1) q.s
def sWidth (q : Cursor) (P : Product) := full P.m P.r P.c (q.t-1) (q.s-1)

def ownChild (q : Cursor) (P : Product) : Cursor :=
  let u := own P.m q.i q.j
  ⟨q.t-1,q.s,q.off+u*q.pWidth P,q.code+q.stride*u,q.stride*count P.m,
    q.i/rowSize P.m,q.j/colSize P.m,!q.neg,q.rank⟩

def sharedChild (q : Cursor) (P : Product) (a b : Nat) : Cursor :=
  let u := shared P.m q.i q.j a b
  ⟨q.t-1,q.s-1,q.off+privateCount P.m*q.pWidth P+u*q.sWidth P,
    q.code+q.stride*(privateCount P.m+u),q.stride*count P.m,
    q.i/rowSize P.m,q.j/colSize P.m,q.neg,(q.rank-q.pCount)%q.sCount⟩

def advance (q : Cursor) (P : Product) : Cursor :=
  if q.t=0 then q else if q.s=0 then q else
  if q.rank<q.pCount then q.ownChild P else
    let a := (q.rank-q.pCount)/q.sCount
    q.sharedChild P (a/3) (a%3)

def walk (q : Cursor) (P : Product) : Nat → Cursor
  | 0 => q
  | n+1 => (q.walk P n).advance P

def unsigned (q : Cursor) (P : Product) (f : Bulk.Factors) (m : Mem) :=
  (descend P.m P.r P.c f q.t q.s (view m q.off) q.code q.stride q.i q.j).val

def value (q : Cursor) (P : Product) (f : Bulk.Factors) (m : Mem) :=
  negate q.neg (q.unsigned P f m)

def listed (q : Cursor) (P : Product) (f : Bulk.Factors) (m : Mem) (n : Nat) : VectorI :=
  fun j => ((q.putRank j).walk P n).value P f m

theorem walk_head (q : Cursor) (P : Product) (n : Nat) :
    q.walk P (n+1)=(q.advance P).walk P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,walk]

theorem walk_done (q : Cursor) (P : Product) (n : Nat) (h : q.t=0 ∨ q.s=0) :
    q.walk P n=q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih]
    rcases h with h|h
    · rw [advance,ite_eq_left h]
    simp [advance,h]

theorem pick_own {q : Cursor} {j : Nat} (P : Product) (ht : 0<q.t) (hs : 0<q.s)
    (hj : j<q.pCount) :
    (q.putRank j).advance P=(q.ownChild P).putRank j := by
  have ht' : (q.putRank j).t≠0 := Nat.ne_of_gt ht
  have hs' : (q.putRank j).s≠0 := Nat.ne_of_gt hs
  have hl : (q.putRank j).rank<(q.putRank j).pCount := hj
  rw [advance,ite_eq_right ht',ite_eq_right hs',ite_eq_left hl]
  rfl

theorem pick_shared {q : Cursor} {a b j : Nat} (P : Product) (ht : 0<q.t) (hs : 0<q.s)
    (hb : b<3) (hj : j<q.sCount) :
    (q.putRank (q.pCount + pair q.sCount (3*a+b) j)).advance P =
      (q.sharedChild P a b).putRank j := by
  let r := q.pCount+pair q.sCount (3*a+b) j
  have ht' : (q.putRank r).t≠0 := Nat.ne_of_gt ht
  have hs' : (q.putRank r).s≠0 := Nat.ne_of_gt hs
  have hl : ¬ (q.putRank r).rank<(q.putRank r).pCount := Nat.not_lt.mpr (Nat.le_add_right ..)
  rw [advance,ite_eq_right ht',ite_eq_right hs',ite_eq_right hl]
  have h1 : (3*a+b)/3=a := by rw [Nat.mul_comm]; exact pair_fst hb _
  have h2 : (3*a+b)%3=b := by rw [Nat.mul_comm]; exact pair_snd hb _
  have hw : (r-q.pCount)/q.sCount=3*a+b := by
    unfold r; rw [Nat.add_sub_cancel_left,pair_fst hj]
  have hv : (r-q.pCount)%q.sCount=j := by
    unfold r; rw [Nat.add_sub_cancel_left,pair_snd hj]
  change (q.putRank r).sharedChild P ((r-q.pCount)/q.sCount/3) ((r-q.pCount)/q.sCount%3)=_
  rw [hw,h1,h2]
  exact congrArg (fun v => (q.sharedChild P a b).putRank v) hv
end Cursor

end RangeMode.AG
