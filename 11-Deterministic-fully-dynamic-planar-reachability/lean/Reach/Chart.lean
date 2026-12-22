module
public import Reach.Normalize

@[expose] public section

/-! Geometry and a bounded signed merge from the facial permutations
and the sum of voltages on each visible gap. -/
namespace Reach.Words
open Flux Signs Contours

variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {s : Signal E} {T : PredV V} {c : Frame V}
    {q : F → List E} {a : Bool → F} {W : List F} {b : Bool → V}
    {k : Bool → List (List E)} {v : Bool → List Bool}

structure Chart [DecidableEq F] (c : Frame V) (T : PredV V) (p : Ends V E)
    (d : Ends F E) (L : List E) (a : Bool → F) (W : List F) (q : F → List E)
    (b : Bool → V) (k : Bool → List (List E)) : Prop where
  fit : Fitted c T
  nonempty : ∀ j, 0 < c.len j
  filled : Tours p d L q
  faces : ∀ j, Universe (a (!j) :: a j :: W)
  path : ∀ j, Gaps p (b j) (b j) (k j) (stops (c.port j) (c.len j))
  edges : ∀ j, (k j).flatten = q (a j)

variable [DecidableEq F]

def Wired (d : Ends F E) (L : List E) (a : Bool → F) (k : Bool → List (List E))
    (s : Signal E) (v : Bool → List Bool) :=
  balance d L s = plus (unit (a false)) (unit (a true)) ∧ ∀ j, v j = signals s (k j)

theorem tour_sums (t : Tours p d L q) (charge : balance d L s = plus (unit (a false)) (unit (a true)))
    (ne : a false ≠ a true) (j : Bool) : parity (q (a j)) s = true := by
  rw [incidence_read t,charge]
  cases j <;> simp [plus,unit,ne,Ne.symm ne]

variable [DecidableEq V]

theorem normalize_both (pl : Plane p d L) (z : Chart c T p d L a W q b k)
    (h : Wired d L a k s v) :
    ∃ u, Ports c T p d L (plus s (delta p (switches c v))) a W q b u := by
  have ne : a false ≠ a true := by
    have diff := (List.nodup_cons.mp (z.faces true).unique).1
    intro e
    exact diff (by simp [e])
  have gap (j) : parity (k j).flatten s = true := by
    rw [z.edges]; exact tour_sums z.filled h.1 ne j
  have parts (j) := normalize z.fit (z.nonempty j) (h.2 j) (z.path j) (gap j)
  refine ⟨fun j => Classical.choose (parts j),z.fit,z.nonempty,z.filled,z.faces,
    fun j => (Classical.choose_spec (parts j)).1,
    fun j => (Classical.choose_spec (parts j)).2.trans (z.edges j),?_⟩
  rw [Flux.sum,pl.rotation.switch,right_zero,h.1]

variable [DecidableEq E]

theorem derive {G : Net V}
    (pl : Plane p d L) (z : Chart c T p d L a W q b k) (h : Wired d L a k s v)
    (arcs : Respects G L p s) : Drawn c T (gauge (switches c v) G) := by
  obtain ⟨u,ports⟩ := normalize_both pl z h
  exact geometry pl ports (renamed_arc arcs _)

end Reach.Words

namespace Reach.Words
open Flux Signs Contours

variable {F E I : Type} [DecidableEq F] [DecidableEq E] {p : Ends Nat E}
    {d : Ends F E} {L : List E} {a : Bool → F} {W : List F} {q : F → List E}
    {b : Bool → Nat} {k : Bool → List (List E)} {v : Bool → List Bool}
    {s : Signal E} {c : Frame Nat} {U T : PredV Nat} {base : Nat}

theorem two_faces {P Q : I → Net Nat} {A B : I → PredV Nat}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet U))
    (privateNodes : Cover Q (fun i => liftSet (B i)) (liftSet U))
    (pieces : ∀ i, Cert (P i) (Q i) U) (keep : ∀ x, T x → U x)
    (pl : Plane p d L) (z : Chart c T p d L a W q b k) (h : Wired d L a k s v)
    (arcs : Respects (join P) L p s) (free : ∀ x, T x → x < base) :
    ∃ out : List Arc, out.length ≤ budget (total c) ∧ limited T base (total c) out ∧
      Cert (gauge (switches c v) (join P)) (graph out) T :=
  Contours.combine physical privateNodes pieces keep _ (derive pl z h arcs) free

end Reach.Words
