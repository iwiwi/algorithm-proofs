module

public import Diameter.Survival

@[expose] public section

/-!
# Interval potential for all retained incidences

The potential is a counting device, with two bits per original
dart. Its computation is unnecessary in the algorithm.
-/

namespace Diameter.Multiple

open Planar.QCircuit PathOrder
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k j : Nat} {L : A.Listing face m} {K : V → Nat}
  {T : Table V D} {d : D}

noncomputable def active (P : Paths A w order) (L : A.Listing face m)
    (l r : Nat) (flip : D → D) (d : D) :=
  decide (Window (P.reverse (A.vertex d)) L l r (flip d))

noncomputable def hits (P : Paths A w order) (L : A.Listing face m)
    (l r : Nat) (ds : List D) :=
  ds.filter (active P L l r id) ++ ds.filter (active P L l r A.rev)

noncomputable def budget (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (l r : Nat) := (hits P L l r S.darts.list).length

theorem budget_cap (S : A.Sphere face n h f) (P : Paths A w order) (L : A.Listing face m)
    (l r : Nat) : budget S P L l r ≤ 2*h := by
  unfold budget hits
  rw [List.length_append,Nat.two_mul]
  exact Nat.add_le_add
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq S.darts.length))
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq S.darts.length))

theorem budget_positive (S : A.Sphere face n h f) (q : Slice P I L l r)
    (ω : Numbered A ord) (ok : Recorded P L l r K T I.nodes) [DecidableEq D] :
    (reduce K ord I T).out.arcs.length ≤ budget S P L l r := by
  have nd := (q.simple.reduce K ord T).unique
  rw [← List.length_map (f:=Arc.last)]
  apply nd.length_le_of_subset
  intro d md
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp md
  obtain ⟨e,mem,t⟩ := sent.mp u
  obtain ⟨p,hit,free,keep,_⟩ := send_iff.mp t
  have charge := sponsored q S ω (q.simple.here _ mem) (ok.get hit).1 free
    (q.simple.original _ mem) keep
  rw [(send_props t).2]
  have all := S.darts.all e.last
  simp only [hits,active,List.mem_append,List.mem_filter,decide_eq_true_eq,all,true_and,
    q.simple.original _ mem,id]
  exact charge

theorem Window.expand {a b : Nat} {t : A.Tree}
    (u : Window t L l r d) (S : A.Sphere face n h f)
    (u1 : a ≤ l) (u2 : r ≤ b) (lm : l < m) (bm : b < m) : Window t L a b d := by
  have le {i j : Nat} (h : i ≤ j) (hm : j < m) :
      rank t L.first (L.atD i) ≤ rank t L.first (L.atD j) := by
    by_cases e : i = j
    · rw [e]; omega
    exact Nat.le_of_lt (outer_less S t L (by omega) hm)
  exact ⟨Nat.le_trans (le u1 lm) u.1,Nat.le_trans u.2 (le u2 bm)⟩

theorem filter_charge (S : A.Sphere face n h f) (P : Paths A w order)
    (L : A.Listing face m) (lj : l ≤ j) (jr : j < r) (rm : r < m)
    (flip : D → D) (ds : List D) :
    (ds.filter (active P L l j flip)).length+(ds.filter (active P L (j+1) r flip)).length ≤
      (ds.filter (active P L l r flip)).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have a : active P L l j flip d → active P L l r flip d := by
      simp only [active,decide_eq_true_eq]
      exact fun w => Window.expand w S (by omega) (by omega) (by omega) rm
    have b : active P L (j+1) r flip d → active P L l r flip d := by
      simp only [active,decide_eq_true_eq]
      exact fun w => Window.expand w S (by omega) (by omega) (by omega) rm
    have c : active P L l j flip d → ¬active P L (j+1) r flip d := by
      simp only [active,decide_eq_true_eq]
      exact fun x y => x.disjoint y S (by omega) (by omega)
    by_cases u : active P L l j flip d
    · simp only [List.filter_cons,u,c u,a u,Bool.false_eq_true,↓reduceIte,List.length_cons]
      omega
    by_cases v : active P L (j+1) r flip d
    · simp only [List.filter_cons,u,v,b v,Bool.false_eq_true,↓reduceIte,List.length_cons]
      omega
    simp only [List.filter_cons,u,v,Bool.false_eq_true,↓reduceIte]
    split <;> first | omega | (rw [List.length_cons]; omega)

theorem budget_split (S : A.Sphere face n h f) (P : Paths A w order)
    (L : A.Listing face m) (lj : l ≤ j) (jr : j < r) (rm : r < m) :
    budget S P L l j + budget S P L (j+1) r ≤ budget S P L l r := by
  have := filter_charge S P L lj jr rm id S.darts.list
  have := filter_charge S P L lj jr rm A.rev S.darts.list
  simp only [budget,hits,List.length_append]
  omega

end Diameter.Multiple
