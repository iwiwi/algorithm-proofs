module
public import Planar.QAugment
public import Planar.QRepair

@[expose] public section

/-! Exact primary lengths on the triangulated graph. A finite artificial
    toll exceeds the largest possible optimum on the input. This module
    concerns the primary component. Tie and crossing fields can be
    appended after it. -/
namespace Planar.QArtificial
open Planar.QAugment Planar.QCircuit Planar.QSplit Planar.Target Planar.QSearch

variable {V E : Type} {G : Graph V E} {w : E → Nat} {W : Nat}

theorem bound_iterate [DecidableEq V] {es : List (Link V)}
    (cost : ∀ e ∈ es, e.cost ≤ W) (s : V) (j : Nat) {t : V} {a : Nat}
    (hit : iterate es (fun _ => true) (seed s) j t = some a) : a ≤ j*W := by
  induction j generalizing t a with
  | zero =>
    simp [iterate,seed] at hit
    omega
  | succ j ih =>
    rw [Nat.succ_mul]
    simp only [iterate,step,↓reduceIte] at hit
    rcases origin hit with e|o
    · exact Nat.le_trans (ih e) (Nat.le_add_right _ _)
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp o
      split at eq
      · have h := cost _ he
        cases b : iterate es (fun _ => true) (seed s) j e.src with
        | none => simp [b,plus] at eq
        | some d =>
          have := ih b
          simp only [b,plus,Option.some.injEq] at eq
          omega
      · contradiction

theorem optimum_bound {n m : Nat} (g : Graph (Fin n) (Fin m))
    {w : Fin m → Nat} (small : ∀ e, w e ≤ W)
    {s t : Fin n} {a : Nat} (finite : Exact g w s t (some a)) : a ≤ n*W := by
  let es := QRepair.direct g w (List.finRange m)
  have h : Presents g w es := QRepair.direct_ok _ (by simp [List.finRange])
  have le : ∀ e ∈ es, e.cost ≤ W := by
    intro e he
    obtain ⟨i,rfl⟩ := (h _).mp he
    exact small _
  have x := exact_unique (search_correct (List.finRange n) (by simp [List.finRange]) h s t) finite
  simpa using bound_iterate le s _ x

variable {n m k : Nat}
def reverseArc (m k : Nat) (d : Incidence (m+k)) : Option (Part (Fin m)) :=
  match d with
  | .edge p =>
    if a : p.ribbon.1.val < m then
      if p.ribbon.2 then none else
        some (p.map (fun _ => ⟨p.ribbon.1.val,a⟩))
    else none
  | _ => none

theorem reverse_arc (p : Part (Fin m)) : reverseArc m k (arc k p) = some p := by
  cases p <;> simp [arc,reverseArc,Part.map,Part.ribbon,Fin.castAdd]

theorem from_arc {d : Incidence (m+k)} {p : Part (Fin m)}
    (e : reverseArc m k d = some p) : arc k p = d := by
  cases d <;> try contradiction
  rename_i a
  cases a with
  | start r | mid r | stop r =>
    obtain ⟨i,b⟩ := r
    cases b <;> simp [reverseArc,Part.ribbon] at e
    all_goals
      obtain ⟨_,rfl⟩ := e
      rfl

variable (g : Map n m k) (ok : spherical g)

def completed : Graph (Node g) (Incidence (m+k)) where
  tail := (plane g ok).vertex
  head d := (plane g ok).vertex ((plane g ok).rev d)

def amount (k fee : Nat) (w : Fin m → Nat) (d : Incidence (m+k)) :=
  match reverseArc m k d with
  | none => fee
  | some p => price w p

theorem arc_amount (k fee : Nat) (w : Fin m → Nat) (p : Part (Fin m)) :
    amount k fee w (arc k p) = price w p := by
  simp [amount,reverse_arc]

theorem assignment (k fee : Nat) (w : Fin m → Nat) (i : Fin m) (c : Nat) :
    amount k fee (set w i c) = set (amount k fee w) (arc k (.mid i)) c := by
  funext d
  by_cases h : d = arc k (.mid i)
  · rw [h,arc_amount]
    simp [price,set]
  rw [set,ite_eq_right h]
  unfold amount
  cases e : reverseArc m k d with
  | none => rfl
  | some p =>
    have ne : p ≠ .mid i := by rintro rfl; exact h (from_arc e).symm
    change price (set w i c) p = price w p
    rw [price_set,set,ite_eq_right ne]

variable {w : Fin m → Nat} {fee : Nat}

theorem lift {s t : Vertex (Fin n) (Fin (m+k))} {a : Nat}
    (p : Walk (subdivide g) (price w) s t a) :
    Walk (completed g ok) (amount k fee w) (embed g s) (embed g t) a := by
  induction p with
  | nil => exact .nil _
  | @cons t a p _ ih =>
    have eq : (completed g ok).head (arc k p) = embed g ((subdivide g).head p) := head g ok _
    rw [←eq] at ih
    have h := Walk.cons (G:=completed g ok) (w:=amount k fee w) (arc k p) ih
    rw [arc_amount] at h
    have eq' : (completed g ok).tail (arc k p) = embed g ((subdivide g).tail p) := tail g ok _
    rwa [eq'] at h

theorem cheap {s t : Node g} {a : Nat}
    (p : Walk (completed g ok) (amount k fee w) s t a)
    (small : a < fee) (v u : Vertex (Fin n) (Fin (m+k)))
    (x : s = embed g v) (y : t = embed g u) :
    Walk (subdivide g) (price w) v u a := by
  induction p generalizing v with
  | nil =>
    rw [embedding g v u (x.symm.trans y)]
    exact .nil _
  | @cons t b d path ih =>
    cases eq : reverseArc m k d with
    | none =>
      simp [amount,eq] at small
      omega
    | some p =>
      have e := from_arc eq
      subst d
      have tail' : embed g ((subdivide g).tail p) = embed g v := (tail _ ok p).symm.trans x
      have q := ih (by omega) ((subdivide g).head p) (head g ok _) y
      rw [←embedding g _ _ tail',arc_amount]
      exact .cons p q

def oldNode (x : Fin n) := embed g (.old x)

theorem walks {s t : Fin n} {a : Nat} (small : a < fee) :
    Walk (completed g ok) (amount k fee w) (oldNode g s) (oldNode g t) a ↔
      Walk (graph g) w s t a := by
  constructor
  · intro p
    have h := cheap g ok p small (.old s) (.old t) rfl rfl
    exact QSplit.contract (G:=graph g) (carrier g) (Fin.castAdd k)
      (fun _ => rfl) (fun _ => rfl) h
  · exact fun p => lift g ok (QSplit.expand (Fin.castAdd k) p)

def decode (fee : Nat) (a : Nat) : Option Nat := if a < fee then some a else none

theorem answer (small : ∀ e, w e ≤ W) (big : n*W < fee)
    {s t : Fin n} {a : Nat}
    (opt : Exact (completed g ok) (amount k fee w) (oldNode g s) (oldNode g t) (some a)) :
    Exact (graph g) w s t (decode fee a) := by
  unfold decode
  split
  · rename_i ha
    refine ⟨(walks g ok ha).mp opt.1,fun b p => ?_⟩
    by_cases lt : b < fee
    · exact opt.2 _ ((walks g ok lt).mpr p)
    · omega
  · rename_i h
    intro b p
    obtain ⟨d,_,best⟩ := p.shorten
    have a' := Nat.lt_of_le_of_lt (optimum_bound _ small best) big
    exact h (Nat.lt_of_le_of_lt (opt.2 _ ((walks g ok a').mpr best.1)) a')

theorem reachable (w : Fin m → Nat) (fee : Nat) (x y : Node g) :
    ∃ d, Exact (completed g ok) (amount k fee w) x y (some d) := by
  have c : ∀ a b, (∃ d, Walk (completed g ok) (amount k fee w) x a d) →
      ∃ d, Walk (completed g ok) (amount k fee w) x b d := by
    apply (valid g ok).link
    intro i p
    obtain ⟨d,h⟩ := p
    exact ⟨_,h.append (Walk.cons (G:=completed g ok) (w:=amount k fee w) i (.nil _))⟩
  obtain ⟨d,p⟩ := c x y ⟨0,.nil _⟩
  obtain ⟨v,_,h⟩ := p.shorten
  exact ⟨v,h⟩

end Planar.QArtificial
