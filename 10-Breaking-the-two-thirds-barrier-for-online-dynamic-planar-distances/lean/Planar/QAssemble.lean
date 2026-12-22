module
public import Planar.QBookRows

@[expose] public section

namespace Planar.QFast
open Planar.QCircuit Planar.QMinimum Planar.Credit Planar.QSettle

variable {V E U : Type} {s : V} {P : Problem V E} {T : Tiles V} {L : List V}
    {r : Labels V} {δ : V → Nat} {n k D H : Nat} {R : Relation V}

def pages (T : Tiles V) (L : List V) (r : Labels V) :=
  L.map (fun v => Page.seed v (r v)) ++ T.map Page.rect

def library (s : V) (xs : List (Page V)) : Book V :=
  ⟨xs.length,fun i => xs[i]?.getD (.seed s none)⟩

def assemble (s : V) (T : Tiles V) (L : List V) (r : Labels V) :=
  library s (pages T L r)

def Seeds (P : Problem V E) (L : List V) (r : Labels V) :=
  ∀ v c, v ∈ L ∧ r v = some c ↔ P.active v ∧ P.seed v c

theorem page_at {xs : List (Page V)} {F : Page V → Prop} :
    (∃ i, i < (library s xs).count ∧ F ((library s xs).get i)) ↔ ∃ p ∈ xs, F p := by
  constructor
  · rintro ⟨i,h,u⟩
    change i < xs.length at h
    exact ⟨_,List.getElem_mem h,by simpa [library,List.getElem?_eq_getElem h] using u⟩
  · rintro ⟨p,u,h⟩
    obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp u
    exact ⟨i,b,by simpa [library,List.getElem?_eq_getElem b] using h⟩

theorem linked (s : V) (u : Represents T (Arc P)) (h : Seeds P L r) :
    Matches P (assemble s T L r) := by
  constructor
  · intro x y c
    unfold Book.edge assemble
    rw [page_at (F:=fun p => p.edge x y c),←u.covers]
    constructor
    · rintro ⟨p,m,e⟩
      rcases List.mem_append.mp m with g|g
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp g
        exact False.elim e
      · obtain ⟨t,q,rfl⟩ := List.mem_map.mp g
        exact ⟨_,q,e⟩
    · rintro ⟨t,q,e⟩
      exact ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,q,rfl⟩)),e⟩
  · intro v c
    unfold Book.base assemble
    rw [page_at (F:=fun p => p.base v c),←h]
    constructor
    · rintro ⟨p,m,e⟩
      rcases List.mem_append.mp m with g|g
      · obtain ⟨x,u,rfl⟩ := List.mem_map.mp g
        obtain ⟨rfl,z⟩ := e
        exact ⟨u,z⟩
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp g
        exact False.elim e
    · rintro ⟨m,e⟩
      exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,m,rfl⟩)),rfl,e⟩

theorem library_volume (s : V) (xs : List (Page V)) :
    (library s xs).volume = total Page.size xs := by
  unfold Book.volume library
  dsimp only
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,total,total,total_map]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
    exact congrArg _ ih

theorem assembled (s : V) (T : Tiles V) (L : List V) (r : Labels V) :
    (assemble s T L r).volume = L.length + grid T := by
  rw [assemble,library_volume,pages,QPiece.total_append,total_map,total_map]
  exact congrArg (· + grid T) ((total_const L 1).trans (Nat.one_mul _))

theorem entries (p : Represents T R) :
    (assemble s T L r).count ≤ L.length+grid T := by
  simpa [assemble,library,pages] using Nat.add_le_add_left p.cost L.length

theorem tall (p : Represents T R) (lim : L.length + grid T ≤ D) :
    (assemble s T L r).valid (D.log2+1) := by
  intro i u
  have q : (assemble s T L r).get i ∈ pages T L r := by
    change i < (pages T L r).length at u
    simp [assemble,library,List.getElem?_eq_getElem u]
  generalize (assemble s T L r).get i = a at *
  rcases List.mem_append.mp q with z|z
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp z
    exact ⟨True.intro,by simp [Page.height]⟩
  · obtain ⟨t,m,rfl⟩ := List.mem_map.mp z
    have b : t.n+t.m ≤ D := Nat.le_trans (dominates Tile.dim m)
      (Nat.le_trans (Nat.le_add_left ..) lim)
    exact ⟨(p.nice _ m).1,Nat.max_le.mpr
      ⟨Nat.succ_le_succ (log_mono (by omega)),Nat.succ_le_succ (log_mono (by omega))⟩⟩

def tariff (D k : Nat) :=
  let H := D.log2 + 1
  D + Heap.rate H * (D+D) + (D+1)*(Tree.joinRate 1 H+2) +
    (k*(H+3)+Book.rate H * D)

theorem enough (p : Represents T R) (lim : L.length+grid T ≤ D) (k : Nat) :
    (assemble s T L r).fee (D.log2+1) k ≤ tariff D k := by
  have a : (assemble s T L r).count ≤ D := Nat.le_trans (entries p) lim
  have b : (assemble s T L r).volume ≤ D := by rwa [assembled]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add b (Nat.mul_le_mul_left _ (Nat.add_le_add b a)))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ a)))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)

variable [DecidableEq V]

theorem assembled_solve (I : Index U n) (f : U → V)
    (t : Starts P s δ) (p : Represents T (Arc P)) (h : Seeds P L r)
    (all : ∀ x, P.active x → ∃ i, f i = x) (cap : I.count (fun u => P.active (f u)) ≤ k)
    (lim : L.length + grid T ≤ D) :
    let b := assemble s T L r
    Complete P δ (b.solve k).result ∧ b.initCost + (b.solve k).work ≤ tariff D k := by
  obtain ⟨u,v,_⟩ := run I f t (linked s p h) (tall p lim)
    (Nat.succ_le_succ (log_mono (Nat.le_trans (entries p) lim))) all cap
  exact ⟨u,Nat.le_trans v (enough p lim k)⟩

end Planar.QFast
