module
public import Planar.SFold

@[expose] public section

namespace Planar.SCPU
open Cell Planar.Credit

universe u
variable {I : Type u} {n : I → Nat} {G : Ctx I}

structure Place (n : I → Nat) where
  i : I
  j : Nat
  below : j < n i

def atPlace (G : Ctx I) (n : I → Nat) :=
  (G.use (Place.i (n:=n))).extend fun v => nat v.j

def withPrev (G : Ctx I) (n : I → Nat) (f : I → Nat → Cell) :=
  (atPlace G n).extend (fun v => f v.i v.j)

theorem atPlace_access (G : Ctx I) (n : I → Nat) :
    Ctx.Access G (atPlace G n) Place.i := Ctx.extend_access ..

theorem atPlace_idx (h : G.Count n) : (atPlace G n).Idx Place.j :=
  ⟨(atPlace G n).here.right,(h.use Place.i).mono (fun v => Nat.le_of_lt v.below)⟩

theorem withPrev_access (G : Ctx I) (n : I → Nat) (f : I → Nat → Cell) :
    Ctx.Access G (withPrev G n f) Place.i :=
  ⟨fun _ => rfl,(withPrev G n f).here.left.left⟩

theorem withPrev_idx (h : G.Count n) (f : I → Nat → Cell) :
    (withPrev G n f).Idx Place.j := (atPlace_idx h).ext _

theorem withPrev_cell (G : Ctx I) (n : I → Nat) (f : I → Nat → Cell) :
    (withPrev G n f).Fast (fun v => f v.i v.j) := (withPrev G n f).here.right

structure Round (n : I → Nat) where
  i : I
  k : Nat
  le : k ≤ n i

namespace Round

def ctx (G : Ctx I) (n : I → Nat) := (G.use (Round.i (n:=n))).extend fun r => nat r.k

def more (r : Round n) := decide (r.k ≠ 0)
abbrev Step (n : I → Nat) := {r : Round n // more r = true}

theorem nz (r : Step n) : r.val.k ≠ 0 := of_decide_eq_true r.property
def down (r : Step n) : Round n :=
  ⟨r.val.i,r.val.k-1, Nat.le_trans (Nat.sub_le ..) r.val.le⟩

def place (r : Step n) : Place n :=
  ⟨r.val.i,r.val.k-1, Nat.lt_of_lt_of_le (by have := nz r;omega) r.val.le⟩

def input (n : I → Nat) (i : I) : Round n := ⟨i,n i,Nat.le_refl _⟩

theorem idx (h : G.Count n) : (ctx G n).Idx k :=
  ⟨(ctx G n).here.right,(h.use Round.i).mono Round.le⟩

theorem test (h : G.Count n) : (ctx G n).Test more :=
  ((idx h).eq (Ctx.Idx.const _ 0)).neg.same (by intro i; simp [more])

abbrev stage (G : Ctx I) (n : I → Nat) :=
  (ctx G n).on (fun r => more r = true)

theorem advance (h : G.Count n) :
    (stage G n).Fast (fun r => (ctx G n).env (down r)) :=
  (stage G n).here.left.pair
    (((idx h).use (Subtype.val : Step n → Round n)).sub (Ctx.Idx.const _ 1)).1

def val (f : I → Nat → Cell) (r : Round n) := f r.i r.k
def stepCost (w : I → Nat → Nat) (r : Round n) :=
  if r.k = 0 then 0 else w r.i (r.k-1)

def budget (w : I → Nat → Nat) (r : Round n) :=
  1+r.k+total (w r.i) (List.range r.k)

theorem charge (w : I → Nat → Nat) (a : Step n) :
    stepCost w a.val + 1 + budget w (down a) ≤ budget w a.val := by
  have u := nz a
  have eq : List.range a.val.k = List.range (a.val.k-1) ++ [a.val.k-1] := by
    rw [←List.range_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  simp only [stepCost,budget,down,ite_eq_right u,eq,QPiece.total_append,total]
  omega

theorem run (h : G.Count n) (f : I → Nat → Cell) (w : I → Nat → Nat)
    (start : G.Fast (fun i => f i 0))
    (step : (withPrev G n f).Paid (fun a => f a.i (a.j+1)) (fun a => w a.i a.j)) :
    (ctx G n).Paid (val f) (budget w) := by
  refine Ctx.unroll (s:=stepCost w) (test h) down ((advance h).paid _) ?_ ?_
    (fun _ => rfl) (charge w) ?_
  · let H := (ctx G n).on (fun r => more r = false)
    have a : Ctx.Access G H (fun r => r.val.i) := ⟨fun _ => rfl,H.here.left⟩
    apply Ctx.Fast.paid
    apply Ctx.Fast.same (start.pull a)
    intro r
    have e := r.property
    simp [more] at e; simp [val,e]
  · let H := (stage G n).extend (fun r => val f (down r))
    have a : Ctx.Access (withPrev G n f) H place :=
      ⟨fun _ => rfl,((advance h).ext _).pair H.here.right⟩
    refine Ctx.Paid.same ((step.pull a).le ?_) ?_
    · intro r; simp [place,stepCost,nz r]
    · intro r
      have := nz r
      simp only [place,val,Nat.sub_add_cancel (by omega : 1 ≤ r.val.k)]
  · intro r _
    unfold stepCost budget
    simp_all [more]

end Round

namespace Ctx

theorem rounds (h : G.Idx n) (f : I → Nat → Cell) (w : I → Nat → Nat)
    (start : G.Fast (fun i => f i 0))
    (step : (withPrev G n f).Paid (fun a => f a.i (a.j+1)) (fun a => w a.i a.j)) :
    G.Paid (fun i => f i (n i)) (fun i => n i + total (w i) (List.range (n i))) := by
  have e : Access (Round.ctx G n) G (Round.input n) := ⟨fun _ => rfl,h.1.add⟩
  refine ((Round.run h.2 f w start step).pull e).weaken ⟨0,?_⟩
  intro i
  simp [scale,Round.budget,Round.input];omega

theorem linear (h : G.Idx n) (f : I → Nat → Cell) (start : G.Fast (fun i => f i 0))
    (step : (withPrev G n f).Fast (fun a => f a.i (a.j+1))) :
    G.Paid (fun i => f i (n i)) n := by
  apply (rounds h f (fun _ _ => 0) start step).le
  intro i; simp [total_const]

end Ctx
end Planar.SCPU
