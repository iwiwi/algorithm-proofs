module

public import Diameter.ExteriorScores

@[expose] public section

/-!
# Distances to one tiny piece

A final target can also be reached by a completely internal path.
Offer that alternative exactly when the source is retained. The
prefix preceding a port is always a global shortest path.
-/

namespace Diameter.Tiny.Data

open Names Meter

variable {V U : Type} [Inhabited V] {G : Graph V} {xs : List (Data V)}
  {δ : V → V → Int} {d : Data V} {x y : V} {t R z : Nat}

def weight (d : Data V) (δ : V → V → Int) (src : U → V) (u : U) (j : Nat) :=
  δ (src u) (d.port j)

def Local (d : Data V) (x : V) (u : Option V) :=
  match u with
  | none => x ∉ d.points
  | some z => x = z ∧ z ∈ d.points

def direct (d : Data V) (u : Option V) (y : V) (Z : Int) :=
  match u with
  | none => True
  | some z => Z ≤ d.value z y

variable (a : World G xs) (metric : Realizes G δ) (m : d ∈ xs)

include a metric m in
theorem options {u : Option V} (src : Local d x u) (target : y ∈ d.points) (Z : Int) :
    Z ≤ δ x y ↔ d.direct u y Z ∧
      ∀ j, j < d.ports.length → Z ≤ δ x (d.port j) + d.value (d.port j) y := by
  have w := a.metric metric x y
  have q := a.valid d m
  constructor
  · intro l
    constructor
    · cases u with
      | none => trivial
      | some z =>
        obtain ⟨rfl,p⟩ := src
        exact Int.le_trans l (w.2 _ (.one ⟨d,m,p,target,rfl⟩))
    intro j hj
    have h := q.support _ (member hj)
    exact Int.le_trans l (w.2 _ ((a.metric metric x (d.port j)).1.append
      (.one ⟨d,m,h,target,rfl⟩)))
  rintro ⟨own,via⟩
  rcases w.1.split (a.region m) target with ⟨inside,_,path⟩|⟨p,i,j,h,r,s,e⟩
  · cases u with
    | none => exact (src inside).elim
    | some z =>
      obtain ⟨rfl,_⟩ := src
      exact Int.le_trans own ((q.price x inside y target).2 _ path)
  obtain ⟨j',l,rfl⟩ := List.mem_iff_getElem.mp (show p ∈ d.ports from h)
  have b := via j' l
  rw [port_at l] at b
  rw [e]
  exact Int.le_trans b (Int.add_le_add ((a.metric metric x _).2 _ r)
    ((q.price _ (q.support _ h) _ target).2 _ s))

def leafTypes (t R : Nat) := (t*Profiles.length R+1)^3

include a metric m in
theorem count (pict : PlanarImage δ) (size : d.Size z t R)
    (ne : d.ports ≠ []) (src : U → V) :
    Counts (d.weight δ src) d.ports.length (leafTypes t R) := by
  let f := Profiles.relative pict.d (pict.toMap ∘ src) (pict.toMap ∘ d.port)
  have eq (x : U) (j : Nat) : delta (d.weight δ src) x j = f x j := by
    simp only [f,delta,weight,Profiles.relative,Function.comp_apply,pict.agrees]
  have bound (x : U) : Profiles.Bounded f R d.ports.length x := by
    intro j hj
    have p := (a.valid _ m).support _ (member (List.length_pos_iff.mpr ne))
    have r := (a.valid _ m).support _ (member hj)
    have h₁ := (a.metric metric).walk (Walk.one (G:=overlay xs)
      (show overlay xs (d.port 0) (d.port j) (d.value (d.port 0) (d.port j)) from
        ⟨_,m,p,r,rfl⟩)) (src x)
    have h₂ := (a.metric metric).walk (Walk.one (G:=overlay xs)
      (show overlay xs (d.port j) (d.port 0) (d.value (d.port j) (d.port 0)) from
        ⟨_,m,r,p,rfl⟩)) (src x)
    have := size.bound _ p _ r
    have := size.bound _ r _ p
    rw [←eq,delta,weight,weight]
    omega
  intro ys sep
  simp only [eq] at sep
  exact Nat.le_trans (Profiles.count pict.S pict.metric pict.draw (pict.toMap ∘ src)
    (pict.toMap ∘ d.port) R d.ports.length (fun x _ => bound x) sep)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ size.ports) _) _)

end Diameter.Tiny.Data
