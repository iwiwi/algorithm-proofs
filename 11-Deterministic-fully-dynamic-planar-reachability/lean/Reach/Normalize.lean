module
public import Reach.Aperture

@[expose] public section

/-! Normalize a lifted tour by switching terminal names. No vertex
in the interiors of the gap walks has to be inspected to compute the
switch when each gap's voltage sum is supplied. -/
namespace Reach.Words
open Flux Signs Contours
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {x y : V} {G : Net V} {s : Signal E} {T : PredV V} {c : Frame V}

inductive Gaps (p : Ends V E) : V → V → List (List E) → List V → Prop where
  | nil (x : V) : Gaps p x x [] []
  | step {x y z : V} {a : List E} {k : List (List E)} {l : List V} :
      Walk p x y a → Gaps p y z k l → Gaps p x z (a::k) (x::l)

def signals (s : Signal E) (k : List (List E)) := k.map (fun w => parity w s)
def accum (v : List Bool) (j : Nat) := parity (v.take j) id
def fixes (s : Signal E) (f : Signal V) (k : List (List E)) (l : List V) (i : Bool) :=
  ∀ j x, l[j]? = some x → f x = (i ^^ accum (signals s k) j)

theorem first_zero (q : List Bool) : accum q 0 = false := rfl

theorem next (a : Bool) (q : List Bool) (i : Nat) :
    accum (a::q) (i+1) = (a ^^ accum q i) := by
  rw [accum,List.take_succ_cons]
  rfl

variable {f : Signal V} {k : List (List E)} {l : List V} {i : Bool}

theorem start {b : List E} (h : fixes s f (b::k) (x::l) i) : f x = i := by
  have a := h 0 x rfl
  rw [first_zero,Bool.xor_false] at a
  exact a

theorem later {b : List E} (h : fixes s f (b::k) (x::l) i) :
    fixes s f k l (i ^^ parity b s) := by
  intro j y m
  have z := h (j+1) y (by simpa using m)
  rw [signals,List.map_cons,next,← Bool.xor_assoc] at z
  exact z

theorem renamed_arc (h : Respects G L p s) (f : Signal V) :
    Respects (gauge f G) L p (plus s (delta p f)) := by
  intro a b e
  obtain ⟨i,m,t,u⟩ := h (swapAt f a) (swapAt f b) e
  have z : joins p i a.1 b.1 := t
  refine ⟨i,m,z,?_⟩
  rw [plus,delta_pair z,← u]
  simp only [swapAt,Bool.xor_assoc]
  rw [Bool.xor_left_comm (f a.1) b.2,← Bool.xor_assoc (f a.1) (f b.1)]
  simp

theorem arrive (w : Walk p x y L) (s : Signal E) (f : Signal V) (i : Bool) :
    ((i ^^ f x) ^^ parity L (plus s (delta p f))) = ((i ^^ parity L s) ^^ f y) := by
  rw [linear,gradient w]
  simp only [Bool.xor_assoc]
  rw [Bool.xor_left_comm (f x) (parity L s)]
  simp

theorem travel (g : Gaps p x y k l) (h : fixes s f k l i) :
    ∃ u, forget u = k.flatten ∧
      Trip (lift p (plus s (delta p f))) (x,i ^^ f x)
        (y,(i ^^ parity k.flatten s) ^^ f y) u (l.map (fun a => (a,false))) := by
  induction g generalizing i with
  | nil =>
    refine ⟨[],rfl,?_⟩
    simp only [List.flatten_nil,List.map_nil,parity,Bool.xor_false]
    exact .endAt (.nil _)
  | @step x y z a k l w _ ih =>
    obtain ⟨u,eu,rest⟩ := ih (later h)
    obtain ⟨r,er,walk⟩ := step_lift w (plus s (delta p f)) (i ^^ f x)
    rw [arrive w] at walk
    have t := rest.before walk
    rw [start h,Bool.xor_self] at t
    refine ⟨r++u,?_,?_⟩
    · rw [forget,List.map_append,List.flatten_cons]
      change forget r ++ forget u = _
      rw [er,eu]
    · rw [List.flatten_cons,append,← Bool.xor_assoc i,start h,Bool.xor_self,List.map_cons]
      exact Trip.visit (a := []) (.nil _) t

theorem head_start (g : Gaps p x y k l) (h : fixes s f k l i) (ne : l ≠ []) : f x = i := by
  cases g with
  | nil => contradiction
  | step => exact start h

def switches (c : Frame V) (v : Bool → List Bool) : Signal V :=
  fun x => accum (v (c.side x)) (c.rank x)

theorem valid_switch (fit : Fitted c T) (j : Bool) {v : Bool → List Bool}
    (good : v j = signals s k) :
    fixes s (switches c v) k (stops (c.port j) (c.len j)) false := by
  intro r a m
  unfold stops at m
  by_cases e : r < c.len j
  · simp [e] at m
    subst a
    obtain ⟨_,q,t⟩ := fit.inside _ _ e
    rw [switches,q,t,good,Bool.false_xor]
  · simp [Nat.le_of_not_gt e] at m

theorem normalize (fit : Fitted c T) {j : Bool} (pos : 0 < c.len j)
    {v : Bool → List Bool} (good : v j = signals s k)
    (g : Gaps p x x k (stops (c.port j) (c.len j)))
    (odd : parity k.flatten s = true) :
    ∃ u, Normal p (plus s (delta p (switches c v))) u (c.port j) (c.len j) x ∧
      forget u = k.flatten := by
  have eq := valid_switch fit j good
  have m : stops (c.port j) (c.len j) ≠ [] :=
    List.ne_nil_of_mem (stops_member _ pos)
  have z := head_start g eq m
  obtain ⟨u,h,t⟩ := travel g eq
  rw [z,odd] at t
  simp only [stops,List.map_map] at t
  exact ⟨u,t,h⟩

end Reach.Words
