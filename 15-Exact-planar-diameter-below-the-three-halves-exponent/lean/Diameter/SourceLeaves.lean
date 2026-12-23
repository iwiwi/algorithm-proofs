module

public import Diameter.AllSources

@[expose] public section

/-!
# Initial arc set

Each marked source is a leaf. There may be several leaves attached
to the same original vertex. Incoming edges of all marked leaves
can be suppressed even when the reference metric includes them.
-/

namespace Diameter.Multiple

open Planar.QCircuit Climb PathOrder

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order}
  {n h f m l r i j k b : Nat} {L : A.Listing face m} {K : V → Nat}
  {x y : V} {d : D} {flag : V → Bool} {vs : List V} {ds : List D}

structure Leaves (A : Layout V D) (flag : V → Bool) : Prop where
  terminal : ∀ d e, flag (A.vertex d) → A.vertex d = A.vertex e → d = e

def original (A : Layout V D) (w : D → Int) (d : D) : Arc V D :=
  ⟨⟨A.End d,A.rev d,w d⟩,A.vertex d,d⟩

def input (A : Layout V D) (w : D → Int) (flag : V → Bool) (vs : List V) (ds : List D) :
    Instance V D :=
  ⟨vs.filter (fun x => !flag x),
   (ds.filter (fun d => !flag (A.vertex d))).map (original A w)⟩

theorem original_valid (P : Paths A w order) (s : V)
    (ne : A.vertex d ≠ s) : ValidArc P s (original A w d) :=
  ⟨P.pos d,P.last s d,fun eq => P.best _ _ _ ne ⟨rfl,eq⟩⟩

theorem original_chosen (P : Paths A w order) {s : V} (ne : x ≠ s) :
    Chosen P s x (original A w ((P.tree s).pick x)) := by
  have n := P.nonroot.mpr ne
  exact ⟨⟨P.pos _,P.cost _ _ ne,.child _ n .self,
    fun _ q => P.turn ne rfl q⟩,(P.tree s).origin _,rfl⟩

theorem listed (S : A.Sphere face n h f) (w : D → Int) (flag : V → Bool) (x : V) :
    x ∈ (input A w flag S.vertices.list S.darts.list).nodes ↔ flag x = false := by
  simp [input,S.vertices.all]

theorem initial_simple (S : A.Sphere face n h f) (w : D → Int) (flag : V → Bool) :
    Simple (A:=A) (input A w flag S.vertices.list S.darts.list) := by
  constructor
  · exact S.vertices.unique.filter _
  · simp [input,Function.comp_def,original]
    exact S.darts.unique.filter _
  · intro e m
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp m
    exact (listed S _ _ _).mpr (by simpa [original] using (List.mem_filter.mp u).2)
  intro e m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem Leaves.next (leaf : Leaves A flag) (P : Paths A w order) {s : V} (ne : x ≠ s) :
    (P.tree s).parent x = s ∨ flag ((P.tree s).parent x) = false := by
  by_cases endAt : (P.tree s).parent x = s
  · exact .inl endAt
  right
  exact Bool.eq_false_iff.mpr (by
    intro hit
    have same := leaf.terminal (A.rev ((P.tree s).pick x)) ((P.tree s).pick ((P.tree s).parent x))
      hit ((P.tree s).origin _).symm
    have rev : (P.tree s).Up (A.rev ((P.tree s).pick x)) :=
      ⟨P.nonroot.mpr endAt,same.symm⟩
    exact (P.tree s).opposite ((P.tree s).up_pick (P.nonroot.mpr ne)) rev)

theorem leaves_keep (S : A.Sphere face n h f) (P : Paths A w order) (leaf : Leaves A flag)
    {s : V} (source : flag s) :
    Preserves P s (input A w flag S.vertices.list S.darts.list) := by
  have diff (x : V) (m : flag x = false) : x ≠ s := by intro eq; subst x; simp [source] at m
  constructor
  · rw [listed,source]; decide
  · intro e m
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp m
    exact original_valid P _ (diff _ (by simpa using (List.mem_filter.mp u).2))
  intro x m
  rw [listed] at m
  have ne := diff x m
  refine ⟨_,?_,?_,original_chosen P ne⟩
  · exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨S.darts.all _,by
      rw [(P.tree s).origin,m]; decide⟩,rfl⟩
  rw [Present,listed]
  exact leaf.next P ne

theorem Leaves.diff (leaf : Leaves A flag) (marked : ∀ i, i < m → flag (L.point i))
    (lt : i < j) (top : j < m) : L.point i ≠ L.point j := by
  intro eq
  have u := leaf.terminal (L.atD i) (L.atD j) (marked _ (by omega)) eq
  have h := L.later i j lt top
  rw [u] at h
  omega

theorem initial_space (S : A.Sphere face n h f) (w : D → Int) (flag : V → Bool) :
    (input A w flag S.vertices.list S.darts.list).arcs.length ≤ h := by
  apply Nat.le_trans _ (Nat.le_of_eq S.darts.length)
  simp [input,List.length_filter_le]

theorem ready (S : A.Sphere face n h f) (P : Paths A w order) (leaf : Leaves A flag)
    (marked : ∀ i, i < m → flag (L.point i)) (count : 0 < m) (room : h < 2^k) :
    Interval P L k (input A w flag S.vertices.list S.darts.list) 0 (m-1) :=
  ⟨by omega,by omega,fun _ _ => leaf.diff marked,
    Nat.lt_of_le_of_lt (initial_space S _ _) room,initial_simple S _ _,
    fun _ _ hi => leaves_keep S P leaf (marked _ (by omega))⟩

end Diameter.Multiple
