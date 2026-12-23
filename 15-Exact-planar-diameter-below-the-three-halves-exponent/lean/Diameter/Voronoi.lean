module

public import Diameter.Exterior
public import Diameter.Unique

@[expose] public section

/-!
# Which competitors are needed at a block?

Priorities are global site numbers. All comparisons use the same
priority even after the deletion of other sites.
-/

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {G : Graph V} {δ : V → V → Int}
  {s u v x : V} {l : Int} {A : Layout V D} {face : D → F}

theorem Realizes.walk (d : Realizes G δ) (p : Walk G u v l) (s : V) :
    δ s v ≤ δ s u + l := (d s v).2 _ ((d s u).1.append p)

theorem Realizes.self (d : Realizes G δ) (v : V) : δ v v = 0 := by
  have lo := d.walk (d v v).1 v
  have hi := (d v v).2 _ (.nil _)
  omega

/-- The score order, including the site priority. -/
def Ahead (p q : Nat) (a b : Int) := a < b ∨ (a = b ∧ p < q)

theorem ahead_exclusive {p q : Nat} {a b : Int} (h : Ahead p q a b) :
    ¬Ahead q p b a := by unfold Ahead at *; omega

theorem ahead_move {p q : Nat} {a b c d t : Int} (h : Ahead p q a b)
    (l : c ≤ a+t) (r : d = b+t) : Ahead p q c d := by unfold Ahead at *; omega

theorem ahead_total {p q : Nat} {a b : Int} (ne : p ≠ q) :
    Ahead p q a b ∨ Ahead q p b a := by unfold Ahead; omega

/-- A winning coloring of a selected subset of sites. -/
structure Cells (δ : V → V → Int) (site : Nat → V) (live : Nat → Prop) where
  color : V → Nat
  selected : ∀ x, live (color x)
  least : ∀ x j, live j → color x ≠ j →
    Ahead (color x) j (δ (site (color x)) x) (δ (site j) x)

namespace Cells

variable {site : Nat → V} {live : Nat → Prop} (C : Cells δ site live)
  {i j : Nat}

theorem beats (win : C.color x = i) (other : live j) (ne : i ≠ j) :
    Ahead i j (δ (site i) x) (δ (site j) x) := by
  subst i
  exact C.least _ _ other ne

theorem owns (hi : live i) (test : ∀ j, live j → i ≠ j →
    Ahead i j (δ (site i) x) (δ (site j) x)) : C.color x = i := by
  apply Classical.byContradiction
  intro ne
  exact ahead_exclusive (C.least _ _ hi ne) (test _ (C.selected x) (Ne.symm ne))

theorem delete {small : Nat → Prop} (T : Cells δ site small) (sub : ∀ j, small j → live j)
    (keep : small (C.color x)) : T.color x = C.color x :=
  T.owns keep (fun _ hj ne => C.least _ _ (sub _ hj) ne)

theorem along_path (dist : Realizes G δ) (win : C.color v = i)
    (p : Walk G u v l) (tight : δ (site i) v = δ (site i) u + l) : C.color u = i := by
  have active : live i := win ▸ C.selected v
  apply Classical.byContradiction
  intro lose
  have better := ahead_move (C.least _ _ active lose) (dist.walk p _) tight
  exact ahead_exclusive better (C.beats win (C.selected _) (Ne.symm lose))

theorem connected (dist : Realizes G δ) (draw : Drawn G A) (i : Nat) :
    A.Connected (fun x => C.color x = i) := by
  intro Q inside a b ha hb
  have along {x y c} (p : Walk G x y c) (win : C.color y = i)
      (tight : δ (site i) y = δ (site i) x + c) : Q x = Q y := by
    induction p with
    | nil => rfl
    | @step x y z c t e p ih =>
      have up := dist.walk (.one e) (site i)
      have down := dist.walk p (site i)
      have ys : δ (site i) z = δ (site i) y + t := by omega
      have cy := C.along_path dist win p ys
      have cx := C.along_path dist cy (.one e) (by omega)
      obtain ⟨d,d1,d2⟩ := draw _ _ _ e
      have eq : Q x = Q y := by
        rw [←d1,←d2]
        exact inside d (d1.symm ▸ cx) (d2.symm ▸ cy)
      exact eq.trans (ih win ys)
  have same (v) (h : C.color v = i) : Q (site i) = Q v :=
    along (dist _ _).1 h (by rw [dist.self,Int.zero_add])
  exact (same a ha).symm.trans (same b hb)

/-- The simple graph of color adjacencies in the rotation system. -/
def Neighbor (A : Layout V D) (i j : Nat) :=
  i ≠ j ∧ ∃ d, C.color (A.vertex d) = i ∧ C.color (A.End d) = j

theorem neighbor_live (h : C.Neighbor A i j) : live i ∧ live j := by
  obtain ⟨_,d,rfl,rfl⟩ := h
  exact ⟨C.selected _,C.selected _⟩

theorem neighbor_symm (ok : A.Valid face) (h : C.Neighbor A i j) :
    C.Neighbor A j i := by
  obtain ⟨ne,d,l,r⟩ := h
  exact ⟨Ne.symm ne,A.rev d,r,by rw [Layout.End,ok.dual]; exact l⟩

/-- Use the first exit on one shortest path to get a neighboring
competitor that still wins the two-site comparison at the target. -/
theorem first_exit (dist : Realizes G δ) (draw : Drawn G A)
    (p : Walk G u v l) (tight : δ (site i) v = δ (site i) u + l)
    (start : C.color u = i) (lost : C.color v ≠ i) :
    ∃ j, C.Neighbor A i j ∧ Ahead j i (δ (site j) v) (δ (site i) v) := by
  induction p with
  | nil => contradiction
  | @step u x v w t e p ih =>
    have up := dist.walk (.one e) (site i)
    have down := dist.walk p (site i)
    have next : δ (site i) v = δ (site i) x + t := by omega
    by_cases yes : C.color x = i
    · exact ih next yes lost
    obtain ⟨d,h1,h2⟩ := draw _ _ _ e
    have live_i : live i := start ▸ C.selected u
    refine ⟨C.color x, ⟨Ne.symm yes,d,by rw [h1,start],by rw [h2]⟩,?_⟩
    exact ahead_move (C.least _ _ live_i yes) (dist.walk p _) next

theorem via_neighbors (dist : Realizes G δ) (draw : Drawn G A)
    (active : C.color (site i) = i) (x : V) :
    C.color x = i ↔ ∀ j, C.Neighbor A i j →
      Ahead i j (δ (site i) x) (δ (site j) x) := by
  constructor
  · intro h j n
    exact C.beats h (C.neighbor_live n).2 n.1
  intro test
  apply Classical.byContradiction
  intro lose
  obtain ⟨j,n,better⟩ := C.first_exit dist draw (dist (site i) x).1
    (by rw [dist.self,Int.zero_add]) active lose
  exact ahead_exclusive better (test _ n)

theorem component {P : V → Prop} (conn : ∀ k, A.Connected (fun x => C.color x = k))
    (h : C.Neighbor A i j) (l : C.color u = i) (r : C.color v = j)
    (has : ∀ x, C.color x = i ∨ C.color x = j → P x) : A.Component P u v := by
  obtain ⟨_,d,hi,hj⟩ := h
  refine ⟨has _ (.inl l),has _ (.inr r),fun Q inside => ?_⟩
  have a : Q u = Q (A.vertex d) := conn i Q
    (fun e s t => inside _ (has _ (.inl s)) (has _ (.inl t))) u _ l hi
  have b : Q (A.End d) = Q v := conn j Q
    (fun e s t => inside _ (has _ (.inr s)) (has _ (.inr t))) _ v hj r
  exact a.trans ((inside _ (has _ (.inl hi)) (has _ (.inr hj))).trans b)

theorem no_cross {m n h f : Nat} (S : A.Sphere face n h f)
    (dist : Realizes G δ) (draw : Drawn G A) (L : A.Listing face m)
    (ordered : ∀ t, t < m → C.color (L.point t) = t)
    {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) (dm : d < m)
    (ac : C.Neighbor A a c) (bd : C.Neighbor A b d) : False := by
  let P x := C.color x = a ∨ C.color x = c
  have conn := C.connected dist draw
  have left : A.Component P (L.point a) (L.point c) :=
    C.component conn ac (ordered _ (by omega)) (ordered _ (by omega)) (fun _ => id)
  have right : A.Component (Layout.Neg P) (L.point b) (L.point d) := by
    apply C.component conn bd (ordered _ (by omega)) (ordered _ dm)
    intro z hz
    unfold Layout.Neg P
    omega
  exact L.separate S ab bc cd dm left right

end Cells
end Diameter
