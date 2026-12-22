module
public import Reach.Wiring

@[expose] public section

/-! Each step consists of an optional long side ending at x and
the old gap from x to the next stop. Count its two possible labels to
verify every row of the incidence system, including parallel wires
and strip loops in the auxiliary graph. -/
namespace Reach.Ribbons
open Flux
attribute [local instance 2000] instBEqOfDecidableEq
variable {I H X F B : Type} {g : Trace I H X F B}

structure Route (g : Trace I H X F B) where
  via : X → Option B
  cells : F → List X
  different : ∀ b, (g.band b).1 ≠ (g.band b).2
  step : ∀ x b, via x = some b ↔ meets g.band b x
  nd : ∀ f, (cells f).Nodup
  occurs : ∀ f x, x ∈ cells f ↔ g.face x = f

theorem star_count {V E : Type} [DecidableEq V] [DecidableEq E]
    {L : List E} {e : E} (u : L.Nodup) (m : e ∈ L) (d : Ends V E) (v : V) :
    (star d v L).count e =
      (if (d e).1 = v then 1 else 0) + (if (d e).2 = v then 1 else 0) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp u
    rw [star,List.count_append,List.count_append]
    by_cases k : a = e
    · subst a
      have miss : e ∉ star d v L := fun z => fresh ((star_mem _ _ _ _).mp z).1
      rw [List.count_eq_zero_of_not_mem miss,Nat.add_zero]
      split <;> split <;> simp
    · rw [ih nd ((List.mem_cons.mp m).resolve_left (Ne.symm k))]
      split <;> split <;> simp [k]

def crossing (r : Route g) (x : X) : List (Sum B H) :=
  match r.via x with
  | none => []
  | some b => [.inl b]

variable (r : Route g) [DecidableEq X]

def close (g : Trace I H X F B) (x : X) : List (Sum B H) :=
  if g.last (g.hole x) = x then [.inr (g.hole x)] else []

def stamp (x : X) := crossing r x ++ close g x

variable [DecidableEq H] [DecidableEq B]

theorem band_step (b : B) (x : X) :
    (stamp r x).count (.inl b) =
      (if x = (g.band b).1 then 1 else 0) + (if x = (g.band b).2 then 1 else 0) := by
  have empty : (close g x).count (.inl b) = 0 := by unfold close; split <;> simp
  rw [stamp,List.count_append,empty,Nat.add_zero]
  have y : (crossing r x).count (.inl b) = if r.via x = some b then 1 else 0 := by
    unfold crossing
    cases r.via x <;> simp [List.count_singleton]
  rw [y]
  have l := r.step x b
  unfold meets at l
  have diff := r.different b
  split <;> split <;> split <;> grind

theorem closing_step (h : H) (x : X) :
    (stamp r x).count (.inr h) = if x = g.last h then 1 else 0 := by
  have empty : (crossing r x).count (.inr h) = 0 := by unfold crossing; cases r.via x <;> simp
  rw [stamp,List.count_append,empty,Nat.zero_add]
  by_cases eq : x = g.last h
  · subst x; simp [close,g.valid]
  · unfold close
    split
    · rename_i e
      have k : g.hole x ≠ h := fun q => eq (e.symm.trans (congrArg _ q))
      simp [k]
    · simp

theorem bands (b : B) (L : List X) :
    (L.flatMap (stamp r)).count (.inl b) =
      L.count (g.band b).1 + L.count (g.band b).2 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.count_append,band_step,ih,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    omega

theorem holes (h : H) (L : List X) :
    (L.flatMap (stamp r)).count (.inr h) = L.count (g.last h) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.count_append,closing_step,ih,List.count_cons]
    simp [Nat.add_comm]

variable [DecidableEq F] [DecidableEq I]

theorem incidence (f : F) :
    ((r.cells f).flatMap (stamp r)).Perm (star (wires g) (.inl f) g.labels) := by
  apply List.perm_iff_count.mpr
  intro e
  rw [star_count g.names.unique (g.names.all e)]
  cases e with
  | inl b => simp [bands,(r.nd f).count,r.occurs,wires]
  | inr h => simp [holes,(r.nd f).count,r.occurs,wires]

end Reach.Ribbons
