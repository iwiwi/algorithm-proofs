module

public import Diameter.Islands

@[expose] public section

/-!
# One distinguished face per component

Each component has at least one designated face. The sum of the
Euler characteristics proves simultaneously that every component
is spherical and that there cannot be two designations in one of them.
-/

namespace Diameter.Islands

open Planar.QCircuit Planar.Credit Cycles

variable {V D F C B : Type} {A : Layout V D} {face : D → F}
  {v : V → C} {g : F → C} {i : C} {n h f m b : Nat}
  {I : Index V n} {J : Index D h} {K : Index F f} {T : Index B b}
  {tag : B → C}

theorem total_equal {xs : List C} {p q : C → Nat}
    (le : ∀ x, p x ≤ q x) (eq : total p xs = total q xs) (mem : i ∈ xs) : p i = q i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [total,total] at eq
    have := total_le xs p q (fun x _ => le x)
    have := le x
    rcases List.mem_cons.mp mem with rfl|l
    · omega
    exact ih (by omega) l

noncomputable def tally (I : Index V n) (u : V → C) (i : C) := I.count (fiber u i)

theorem sum_tally (I : Index V n) (M : Index C m) (u : V → C) :
    total (tally I u) M.list = n := total_fibers I M u

theorem tally_pos (I : Index V n) (u : V → C) (x : V) : 0 < tally I u (u x) := by
  have one : I.count (fun y => y = x) ≤ tally I u (u x) :=
    I.mono _ (fun _ eq => by rw [eq]; rfl)
  rwa [I.single] at one

theorem tally_single {u : V → C} {x y : V}
    (count : tally I u (u x) = 1) (eq : u x = u y) : x = y := by
  let P := fiber u (u x)
  let a : {v // P v} := ⟨x,rfl⟩
  let b : {v // P v} := ⟨y,eq⟩
  let J := I.subtype P
  have h : J.key a = J.key b := by
    apply Fin.ext
    have c : I.count P = 1 := count
    omega
  exact congrArg Subtype.val (J.inj h)

structure Covers (v : V → C) (tag : B → C) : Prop where
  hit : ∀ x, ∃ t, v x = tag t
  real : ∀ t, ∃ x, v x = tag t

namespace Labels

variable (t : Labels A face v g)
include t

theorem local_bound (I : Index V n) (J : Index D h) (K : Index F f) (x : V) :
    2*(tally I v (v x)+tally K g (v x)) ≤ tally J (byDart A v) (v x)+4 :=
  euler_bound (t.valid (v x)) ⟨x,rfl⟩ (I.subtype _) (J.subtype _) (K.subtype _)

theorem basic (c : Covers v tag) (I : Index V n) (J : Index D h)
    (K : Index F f) (T : Index B b) (i : C) :
    2*(tally I v i+tally K g i) ≤ tally J (byDart A v) i+4*tally T tag i := by
  by_cases p : ∃ x, i = v x
  · obtain ⟨x,rfl⟩ := p
    obtain ⟨s,e⟩ := c.hit x
    have pos : 0 < tally T tag (v x) := by rw [e]; exact tally_pos T tag s
    have := t.local_bound I J K x
    omega
  have a : tally I v i = 0 := I.zero _ (fun x h => p ⟨x,h⟩)
  have b : tally K g i = 0 := by
    apply K.zero
    intro y q
    obtain ⟨d,rfl⟩ := t.regions.full y
    exact p ⟨_,q.trans (t.place d).symm⟩
  rw [a,b]; omega

theorem exact_count (c : Covers v tag) (M : Index C m) (I : Index V n) (J : Index D h)
    (K : Index F f) (T : Index B b) (euler : 2*(n+f) = h+4*b) (i : C) :
    2*(tally I v i+tally K g i) = tally J (byDart A v) i+4*tally T tag i := by
  apply total_equal (p:=fun i => 2*(tally I v i+tally K g i))
    (q:=fun i => tally J (byDart A v) i+4*tally T tag i)
    (t.basic c I J K T) _ (M.all i)
  rw [total_scale,total_add,total_add,total_scale,sum_tally,sum_tally,sum_tally,sum_tally]
  exact euler

theorem saturation (c : Covers v tag) (M : Index C m) (I : Index V n) (J : Index D h)
    (K : Index F f) (T : Index B b) (euler : 2*(n+f) = h+4*b) (s : B) :
    tally T tag (tag s) = 1 ∧
    2*(tally I v (tag s)+tally K g (tag s)) = tally J (byDart A v) (tag s)+4 := by
  obtain ⟨x,hx⟩ := c.real s
  have lim := t.local_bound I J K x
  rw [hx] at lim
  have q := t.exact_count c M I J K T euler (tag s)
  have := tally_pos T tag s
  omega

end Labels
end Diameter.Islands
