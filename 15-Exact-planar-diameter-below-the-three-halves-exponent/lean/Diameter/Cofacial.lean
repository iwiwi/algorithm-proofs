module

public import Diameter.SiteBook

@[expose] public section

/-!
# Nonnegative lengths and arbitrary selected corners

There are no tree or distance inputs. The returned schedule can be
used to build both the primal and the dual indices.
-/

namespace Diameter.Cofacial

open Planar.QCircuit Cycles TimeLine Attach RootMetric

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f k m : Nat}
  {L : A.Listing face m} {p : D → Option (Fin m)} {g : Fin m → D}
  {w : D → Int} {z : Multiple.Index V D}

def limit (h m k : Nat) := Multiple.size (h+m*2) m k
def price (k : Nat) := Multiple.queryFee k k + 4

def fee (n h m k : Nat) := 12+m*(k+4)+(k+5)*h+
    Multiple.cost (n+m) (h+m*2) m k + 4*limit h m k

structure Correct (A : Layout V D) (w : D → Int) (m : Nat) (source : Nat → V)
    (k : Nat) (z : Multiple.Index V D) : Prop where
  unused : ∀ i, m ≤ i → now i z.changes = []
  trees : ∀ i, i < m → ∃ t : A.Tree, t.root = source i ∧ Trees.Scheduled t z.changes i ∧
    RootMetric t w (fun x => (z.query i x).out)
  cost : ∀ i, i < m → ∀ x, (z.query i x).work ≤ price k
  unique : ∀ i, i < m → ((now i z.changes).map Prod.fst).Nodup

theorem projected_unique (jobs : Trees.Parents (Node V m) (Dart D m)) (i : Nat)
    (h : ((now i jobs).map Prod.fst).Nodup) :
    ((now i (project jobs)).map Prod.fst).Nodup := by
  induction jobs with
  | nil => simp [project,now]
  | cons z zs ih =>
    obtain ⟨a,b,node,dart⟩ := z
    rw [now_cons] at h
    have t : ((now i zs).map Prod.fst).Nodup := by
      split at h
      · exact (List.nodup_cons.mp h).2
      exact h
    have e := ih t
    rcases node with v|v <;> rcases dart with d|d <;>
      simp only [project,List.filterMap_cons,clip] <;> try exact e
    rw [now_cons]
    split
    next u =>
      refine List.nodup_cons.mpr ⟨?_,e⟩
      rw [ite_eq_left u] at h
      intro q
      obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp q
      exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨_,(projected zs i x y).mp m,rfl⟩)
    exact e

theorem Correct.shortest {s : Nat → V} (ok : Correct A w m s k z) (i : Nat)
    (hi : i < m) (x : V) : Shortest (Multiple.network A w) (s i) x (z.query i x).out := by
  obtain ⟨t,eq,_,a⟩ := ok.trees i hi
  rw [←eq]; exact a.shortest _

def unwrap (n : Nat) (z : Multiple.Index (Node V m) (Dart D m)) : Multiple.Index V D :=
  ⟨project z.changes,fun i x =>
    let v := z.query i (.inl x)
    ⟨(v.out - 1) / n,v.work+4⟩⟩

def src (A : Layout V D) (d : D) (m i : Nat) : Node V m :=
  if u : i < m then .inr ⟨i,u⟩ else .inl (A.vertex d)

theorem src_eq (S : A.Sphere face n h f) (ok : Corner p (select L)) :
    src A L.first m = (listing S ok).point := by
  funext i
  by_cases hi : i < m
  · rw [src,dite_eq_left hi]
    exact (listing_point S ok ⟨i,hi⟩).symm
  simp [Layout.Listing.point,listing,src,atTip,extend,hi]

theorem project_empty (x : Trees.Parents (Node V m) (Dart D m)) (i : Nat)
    (q : now i x = []) : now i (project x) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨v,d⟩ hit
  have z := (projected x i v d).mp hit
  simp [q] at z

variable [DecidableEq D] [Inhabited V] [Inhabited D]

local instance fallback {X Y : Type} [Inhabited X] : Inhabited (X ⊕ Y) := ⟨.inl default⟩

def build (A : Layout V D) (I : Index V n) (J : Index D h) (w : D → Int)
    (d : D) (g : Fin m → D) (k : Nat) : Meter (Multiple.Index V D) :=
  let b := book J g
  let J' := J.sum ((Index.fin m).times Index.bool)
  let z := Multiple.solve (extend A (whereAt m J b.out) g) (I.sum (Index.fin m)) J'
    (weights (scale n w)) (code J') mark m (src A d m) k
  ⟨unwrap n z.out,b.work+8+z.work+4*z.out.changes.length⟩

theorem build_spec (S : A.Sphere face n h f) (L : A.Listing face m)
    (ok : ∀ e, 0 ≤ w e) (count : 0 < m) (cap : n+m ≤ 2^k) (room : h+m*2 < 2^k) :
    let z := build A S.vertices S.darts w L.first (select L) k
    Correct A w m L.point k z.out ∧ z.out.changes.length ≤ limit h m k ∧
    z.work ≤ fee n h m k := by
  let b := book S.darts (select L)
  let p := whereAt m S.darts b.out
  have prep := book_spec S.darts (k:=k) (by omega) L
  have whereOk : Corner p (select L) := prep.1
  let G := sphere S whereOk
  let T := listing S whereOk
  let len := weights (m:=m) (scale n w)
  let ord := code G.darts
  let A' := extend A p (select L)
  have positive (d : Dart D m) : 0 < len d := by
    rcases d with d|e
    · exact scaled_pos w ok n d
    · exact Int.zero_lt_one
  have one : ∀ d e, ord d = ord e → d = e :=
    (codes G.darts (Nat.le_of_lt room)).one
  have ex := Multiple.optimal G.toValid (fun d => Int.le_of_lt (positive d))
  let δ := fun x y => (ex x y).choose
  have real : Realizes (Multiple.network A' len) δ := fun x y => (ex x y).choose_spec
  obtain ⟨P,_⟩ := Multiple.paths_exist G.toValid positive one real
  have marked (j : Nat) (hj : j < m) : mark (T.point j) := by
    have z : T.point j = .inr ⟨j,hj⟩ := listing_point S whereOk ⟨j,hj⟩
    rw [z]; rfl
  let z := Multiple.solve A' G.vertices G.darts len ord mark m T.point k
  obtain ⟨pass,ln,wk⟩ := Multiple.solve_spec G P (leaves _ _ _) marked count room cap (by omega)
  unfold build
  rw [src_eq S whereOk]
  change Correct A w m L.point k (unwrap n z.out) ∧
    (project z.out.changes).length ≤ limit h m k ∧
    b.work+8+z.work+4*z.out.changes.length ≤ fee n h m k
  have small : z.out.changes.length ≤ limit h m k := ln
  have work : z.work ≤ Multiple.cost (n+m) (h+m*2) m k := wk
  have setup : b.work ≤ 4+m*(k+4)+(k+5)*h := prep.2
  refine ⟨⟨fun i hi => project_empty _ _ (pass.empty i (.inr (by omega))),?_,?_,?_⟩,
    Nat.le_trans (List.length_filterMap_le _ _) small,by unfold fee; omega⟩
  · intro i hi
    let j : Fin m := ⟨i,hi⟩
    have eq : T.point i = .inr j := listing_point S whereOk j
    have out := pass.parents i (by omega) (by omega)
    change Multiple.RowsMatch P (T.point i) _ _ at out
    rw [eq] at out
    have converted := emitted S whereOk j out
    refine ⟨restricted P j S.toValid,rfl,converted,?_⟩
    have e : (fun x => ((unwrap n z.out).query i x).out) = decode n (dist P j) := by
      funext x
      have a := (pass.length i (by omega) (by omega) (.inl x)
        ((Multiple.listed G len mark _).mpr rfl)).1
      change (z.out.query i (.inl x)).out = P.dist (T.point i) (.inl x) at a
      change ((z.out.query i (.inl x)).out - 1) / n = _
      rw [a,eq]; rfl
    rw [e]
    exact unscale S.vertices ok (compatible P j S.toValid)
  · intro i hi x
    exact Nat.add_le_add_right (pass.length i (by omega) (by omega) (.inl x)
      ((Multiple.listed G len mark _).mpr rfl)).2 _
  intro i hi
  apply projected_unique
  exact (pass.parents i (by omega) (by omega)).1.nodup_iff.mpr (G.vertices.unique.filter _)

end Diameter.Cofacial
