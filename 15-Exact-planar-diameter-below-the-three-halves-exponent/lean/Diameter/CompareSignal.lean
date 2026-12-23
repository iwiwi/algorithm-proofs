module

public import Diameter.CompareCost

@[expose] public section

namespace Diameter.Probe

open Planar.QCircuit Multiple TimeLine

variable {V D F : Type} {A : Layout V D} {face : D → F} {P W n h f m k : Nat}
  {w : D → Int} {t : Int} {s : V} {q : V → Int} {T : (map A).Tree}
  {p : Node V D → Int} {d : D}

theorem comparison (ok : A.Valid face) (hi : ∀ e, w e ≤ (P : Int)) (u : -(W : Int) ≤ t)
    (δ : ∀ x, Shortest (network A w) s x (q x))
    (root : T.root = .inl s) (r : RootMetric T (price w P W t) p) (d : D) :
    T.pick (.inr d) = .toY d ↔ t < q (A.vertex d) - q (A.End d) := by
  have eq (x) : p x = potential A q W t x := by
    have h := r.shortest x
    rw [root] at h
    exact h.agree (optimal δ ok hi u x)
  have cases : T.pick (.inr d) = .toX d ∨ T.pick (.inr d) = .toY d := by
    have h := T.origin (.inr d)
    cases e : T.pick (.inr d) <;> rw [e] at h <;> try contradiction
    · exact .inl (congrArg Dart.toX (Sum.inr.inj h))
    exact .inr (congrArg Dart.toY (Sum.inr.inj h))
  have a := r.step (.inr d) (by simp [root])
  rw [eq,eq,Layout.Tree.parent] at a
  rcases cases with e|e
  · rw [e] at a ⊢
    change potential A q W t (.inr d) = 2*q (A.vertex d)+base W at a
    rw [potential] at a
    exact ⟨by intro;contradiction,by intro;omega⟩
  rw [e] at a ⊢
  change potential A q W t (.inr d) = 2*q (A.End d)+(base W+1+2*t) at a
  rw [potential] at a
  exact ⟨fun _ => by omega,fun _ => rfl⟩

abbrev Events (V D : Type) := Trees.Parents (Node V D) (Dart D)

def keep : Span (Node V D × Dart D) → Option (Span D)
  | ⟨l,r,_,.toY d⟩ => some ⟨l,r,d⟩
  | _ => none

def signals (xs : Events V D) := xs.filterMap keep

def project : Dart D → Option D
  | .toY d => some d
  | _ => none

theorem time (i : Nat) (xs : Events V D) :
    now i (signals xs) = (now i xs).filterMap (fun x => project x.2) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨a,b,v,d⟩ := z
    unfold signals at *
    cases d <;> simp only [List.filterMap_cons,keep] <;> rw [now_cons]
    all_goals
      try rw [now_cons]
      split <;> simp [project,ih]

theorem heads (xs : List (Node V D × Dart D)) (nd : (xs.map Prod.fst).Nodup)
    (e : ∀ x d, (x,d) ∈ xs → (map A).vertex d = x) :
    (xs.filterMap (fun x => project x.2)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    obtain ⟨v,d⟩ := z
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have t := ih tail (fun _ _ m => e _ _ (List.mem_cons_of_mem _ m))
    rw [List.filterMap_cons]
    cases d <;> first | exact t | skip
    next d =>
      refine List.nodup_cons.mpr ⟨?_,t⟩
      intro m
      obtain ⟨⟨x,f⟩,p,q⟩ := List.mem_filterMap.mp m
      cases f <;> try contradiction
      next j =>
        obtain rfl := Option.some.inj q
        have h := e _ _ (.head _)
        have a := e _ _ (.tail _ p)
        exact absent (List.mem_map.mpr ⟨_,p,a.symm.trans h⟩)

theorem active (ok : A.Valid face) (hi : ∀ e, w e ≤ (P : Int)) (u : -(W : Int) ≤ t)
    (δ : ∀ x, Shortest (network A w) s x (q x))
    (root : T.root = .inl s) (r : RootMetric T (price w P W t) p)
    {xs : Events V D} {i : Nat} (sch : Trees.Scheduled T xs i)
    (nd : ((now i xs).map Prod.fst).Nodup) :
    (now i (signals xs)).Nodup ∧
    ∀ d, d ∈ now i (signals xs) ↔ t < q (A.vertex d) - q (A.End d) := by
  have h (x v) (e : (x,v) ∈ now i xs) : (map A).vertex v = x := by
    rw [←((sch ..).mp e).2,T.origin]
  rw [time]
  refine ⟨heads _ nd h,?_⟩
  intro d
  rw [←comparison ok hi u δ root r,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,a⟩,m,e⟩
    cases a <;> try contradiction
    next j =>
      obtain rfl := Option.some.inj e
      have eq : .inr j = x := h _ _ m
      subst x
      exact ((sch ..).mp m).2
  intro e
  exact ⟨(.inr d,.toY d),(sch ..).mpr ⟨by simp [root],e⟩,rfl⟩

end Diameter.Probe
