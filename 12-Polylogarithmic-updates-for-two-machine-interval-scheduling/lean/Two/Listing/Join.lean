module
public import Two.Listing.Restore

@[expose] public section
namespace Two.Label.Rope

open Machine Cell

/-- Compile a join on the longer of two spines. The difference in
ranks is exactly the number of recursive edges. -/
structure Glue where
  a : Rope
  b : Rope
  n : Nat
  cap : Nat
  large : a.Level
  small : b.Level
  eqn : a.rank=b.rank+n
  fits : a.rank+2≤cap

namespace Glue

def ctx : Context Glue where
  input i := pair i.a.bytes i.b.bytes
  size i := i.cap
  ample i := by have := i.fits; omega

def growAt (d : Bool) (i : Glue) := grow d i.b i.n i.a
def budget (i : Glue) := i.n+1
def more (i : Glue) := i.n ≠ 0

theorem tall (j : Subtype more) : 0 < j.val.a.rank := by
  have p : j.val.n ≠ 0 := j.property
  have := j.val.eqn
  omega

def down (d : Bool) (j : Subtype more) : Glue where
  a := edge d j.val.a
  b := j.val.b
  n := j.val.n-1
  cap := j.val.cap
  large := (Good.edge_part j.val.large (tall j) d).1
  small := j.val.small
  eqn := by
    have hn : j.val.n ≠ 0 := j.property
    have p := (Good.edge_part j.val.large (tall j) d).2
    have e := j.val.eqn
    omega
  fits := by
    have p := (Good.edge_part j.val.large (tall j) d).2
    have f := j.val.fits
    omega

theorem descent (d : Bool) (j : Subtype more) :
    growAt d j.val = restore d j.val.a (growAt d (down d j)) := by
  have h : 0 < j.val.n := Nat.pos_of_ne_zero j.property
  unfold growAt
  conv => lhs; rw [← Nat.sub_add_cancel h,grow]
  rfl

def fst : Fast 0 ctx (fun i => i.a.bytes) := (Fast.input ctx).left
def snd : Fast 0 ctx (fun i => i.b.bytes) := (Fast.input ctx).right

theorem s1 : Poly ctx (fun i => i.a.rank) :=
  (Poly.size ctx).mono fun i => by change i.a.rank≤i.cap; have := i.fits; omega

theorem s2 : Poly ctx (fun i => i.b.rank) :=
  s1.mono fun i => by have := i.eqn; omega

theorem ok (d : Bool) (i : Glue) :
    (growAt d i).Level ∧ (growAt d i).rank ≤ i.a.rank+1 := by
  obtain ⟨v,_,h⟩ := grow_ok d i.large i.small i.eqn
  exact ⟨v,by unfold growAt; rcases h with h|h <;> omega⟩

def test : Test 0 ctx more :=
  ((level fst s1).eqNat (level snd s2)).neg.iff (fun i => by unfold more; have := i.eqn; omega)

def code (d : Bool) : Work 0 ctx budget (fun i => (growAt d i).bytes) := by
  apply Work.path test (down d) (fun _ => rfl) (fun _ => 1) (by
    intro j
    have h : j.val.n ≠ 0 := j.property
    simp only [budget,down]
    omega)
  · have q := Access.reject ctx more
    exact ((twoD d fst snd s1 s2).atCtx q).weaken (fun _ => Nat.succ_pos _)
      |>.eq fun j => by
        have h : j.val.n=0 := Decidable.byContradiction j.property
        rw [growAt,h,grow]
  · have q := Access.keep ctx more
    have y := snd.atCtx q
    exact (spine d (fst.atCtx q) tall).both y
  · let ans := fun j : Subtype more => (growAt d (down d j)).bytes
    have q := (Access.keep ctx more).comp (Access.plus (ctx.keep more) ans)
    have v := Fast.last (d:=0) (ctx.keep more) ans
    have p : Poly (ctx.keep more) (fun j => (growAt d (down d j)).rank) := by
      apply (s1.atCtx (Access.keep ctx more)).mono
      intro j
      have h := (ok d (down d j)).2
      exact Nat.le_trans h (Nat.le_of_eq (Good.edge_part j.val.large (tall j) d).2)
    exact (repair d (fst.atCtx q) v (s1.atCtx q) (p.atCtx (Access.plus _ ans))
      (fun _ => Glue.large _) (fun j => (ok d (down d j)).1) tall).eq fun j => by
        rw [descent d j]; rfl

end Glue

variable {I : Type} {D : Context I} {a b : I → Rope}

def graft (d : Bool) (x : Fast 0 D (fun i => (a i).bytes)) (y : Fast 0 D (fun i => (b i).bytes))
    (p : Poly D (fun i => (a i).rank)) (lv : ∀ i, (a i).Level) (bv : ∀ i, (b i).Level)
    (e : ∀ i, (b i).rank ≤ (a i).rank) :
    Fast 1 D (fun i => (grow d (b i) ((a i).rank-(b i).rank) (a i)).bytes) := by
  let instanceFor := fun i => Glue.mk (a i) (b i) ((a i).rank-(b i).rank) ((a i).rank+2)
    (lv i) (bv i) (Nat.add_sub_of_le (e i)).symm (Nat.le_refl _)
  have g := (Glue.code d).fromContext instanceFor (x.both y) (p.add (.const D 2))
  exact g.fast ((p.add (.const D 1)).mono fun i => Nat.succ_le_succ (Nat.sub_le ..))

def merge (x : Fast 0 D (fun i => (a i).bytes)) (y : Fast 0 D (fun i => (b i).bytes))
    (p : Poly D (fun i => (a i).rank)) (q : Poly D (fun i => (b i).rank))
    (lv : ∀ i, (a i).Level) (bv : ∀ i, (b i).Level) :
    Fast 1 D (fun i => (join (a i) (b i)).bytes) := by
  apply (((level y q).leNat (level x p)).raiseTo 1).choose
  · intro J E f r h
    exact (graft false (x.atCtx r) (y.atCtx r) (p.atCtx r) (fun _ => lv _)
      (fun _ => bv _) h).eq fun i => by rw [join,ite_eq_left (h i)]
  intro J E f r h
  exact (graft true (y.atCtx r) (x.atCtx r) (q.atCtx r) (fun _ => bv _)
    (fun _ => lv _) (fun i => Nat.le_of_not_ge (h i))).eq fun i => by
      rw [join,ite_eq_right (h i)]

end Two.Label.Rope
