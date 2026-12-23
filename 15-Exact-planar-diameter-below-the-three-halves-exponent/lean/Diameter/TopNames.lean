module

public import Diameter.CompressHole
public import Diameter.Records

@[expose] public section

/-!
# Weight names at the top division
-/

namespace Diameter

open Planar.QCircuit Names

structure Supply (V : Type) (k : Nat) where
  v : Nat
  I : Index V v
  cap : v ≤ 2^k
  xs : List (Tiny.Data V)
  R : Nat

variable {V : Type} {k : Nat} {t z : Nat}

structure Supply.Valid (q : Supply V k) (G : Graph V) (H z t : Nat) : Prop where
  world : Tiny.World G q.xs
  size : ∀ d ∈ q.xs, d.Size z t q.R
  room : Tiny.geometry q.v q.xs.length H t q.R k

namespace Opening.Panel

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m : Nat} {o : Origin G} {r : Gallery u face n} {p : u.p.F}
  {ht : X → Nat} {δ : o.Point → o.Point → Int}

variable (l : Panel r o p k) (a : Sizes) (q : Supply o.Point k)
  {c : Cuts l.sites.b m}

def widthFee (a : Sizes) := 6*a.T*a.T*a.W

def topNames [Inhabited o.Point] (c : Cuts l.sites.b m) :=
  Tiny.globalNames q.I q.cap q.xs c l.source a.H (widthFee a) q.R

def topPrice (m z t : Nat) :=
  Tiny.globalPrice q.v k q.xs.length a.T z t q.R (widthFee a) a.R l.sites.b m

theorem topNames_spec [Inhabited o.Point] (S : G.Sphere face n h f)
    (metric : Realizes o.original δ) (pos : ∀ x y c, o.original x y c → 0 ≤ c)
    (bound : ∀ x y, (δ x y).natAbs ≤ a.H) (grade : Graded o a.W ht) (faith : o.Exact)
    (data : q.Valid o.original a.H z t) (goals : ∀ i, Tiny.terminal q.xs (l.source i))
    (big : Cuts.Aligned l.place a.T c) (wide : 0 < a.T) :
    let s := l.topNames a q c
    Full c (fun x i => δ x (l.source i)) a.R s.out ∧ s.work ≤ l.topPrice a q m z t := by
  obtain ⟨pict⟩ := Tiny.picture S faith metric
  refine Tiny.global_spec q.I q.cap data.world metric pict pos bound data.size data.room
    goals (Cuts.width big wide) (l.globalSize S grade faith big wide id
      (fun x i => metric x (l.source i))) ?_
  intro i x j _
  obtain ⟨⟨_,p,l₁⟩,⟨_,p',l₂⟩⟩ := (l.sameGap S grade faith (c.col i j) (c.col i 0)
    (Nat.le_of_lt (Cuts.nearby big wide (c.col_mem i j) (c.col_mem i 0)))
    (Nat.le_of_lt (Cuts.nearby big wide (c.col_mem i 0) (c.col_mem i j)))).2
  have := metric.walk p x
  have := metric.walk p' x
  unfold widthFee
  omega

end Opening.Panel
end Diameter
