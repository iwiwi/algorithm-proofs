module

public import Diameter.Frontier
public import Diameter.Exterior

@[expose] public section

/-!
# Settlement order and its graph interpretation

The reference labels are used only in proofs. Under positive lengths
they are simply shortest distances from the extra vertex. With zero
arcs the input order must respect all non-loop zero arcs, as in a
topologically numbered condensation.
-/

namespace Diameter.Search

open Bid

variable {g : Network} {d : Nat → Int} {n i j : Nat} {xs : List Bid}

def History (d : Nat → Int) (n : Nat) (xs : List Bid) :=
  Prefix d n xs ∧ xs.Pairwise (fun x y => y ≤ x)

theorem History.extend (p : History d n xs) (l : Least d n xs i) :
    History d n (priority d i::xs) :=
  ⟨p.1.extend l,List.pairwise_cons.mpr ⟨fun x h => p.1.2.2.2 x h _ l.1 l.2.1,p.2⟩⟩

theorem Labels.initial (p : Labels g n d) : History d n [⟨0,n⟩] := by
  refine ⟨⟨by simp,by simp [Known],?_,?_⟩,by simp⟩
  · intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Nat.le_refl _,p.start.symm⟩
  · intro x m i hi unseen
    obtain rfl := List.mem_singleton.mp m
    have ne : n ≠ i := fun e => unseen ⟨⟨0,n⟩,by simp,e⟩
    exact .inl (p.positive i (by omega))

theorem Prefix.missing (_p : Prefix d n xs) (len : xs.length ≤ n) :
    ∃ i, i ≤ n ∧ ¬Known xs i := by
  apply Classical.byContradiction
  intro no
  have sub : List.range (n+1) ⊆ xs.map Bid.dst := by
    intro i m
    have hi := List.mem_range.mp m
    exact List.mem_map.mpr (Classical.byContradiction fun miss => no ⟨i,by omega,miss⟩)
  have := List.nodup_range.length_le_of_subset sub
  rw [List.length_range,List.length_map] at this
  omega

theorem Prefix.full (p : Prefix d n xs) (len : xs.length = n+1) :
    (xs.map Bid.dst).Perm (List.range (n+1)) := by
  have sub : xs.map Bid.dst ⊆ List.range (n+1) := by
    intro i m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (Nat.lt_succ_of_le (p.2.2.1 _ h).1)
  rw [List.perm_ext_iff_of_nodup p.1 List.nodup_range]
  intro i
  refine ⟨fun m => sub m,?_⟩
  intro m
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,p.1⟩
  have := nd.length_le_of_subset (List.cons_subset.mpr ⟨m,sub⟩)
  rw [List.length_cons,List.length_map,List.length_range] at this
  omega

theorem Labels.least (lab : Labels g n d) (p : Prefix d n xs) (len : xs.length ≤ n) :
    ∃ i, Least d n xs i := by
  obtain ⟨j,hj,miss⟩ := p.missing len
  let eligible (c : Nat) := ∃ j, j ≤ n ∧ ¬Known xs j ∧ (d j).toNat = c
  obtain ⟨k,⟨u,hu,mu,eq⟩,best⟩ := Planar.least_witness eligible ⟨j,hj,miss,rfl⟩
  let good (v : Nat) := v ≤ n ∧ ¬Known xs v ∧ (d v).toNat = k
  obtain ⟨v,⟨top,mv,dv⟩,first⟩ := Planar.least_witness good ⟨hu,mu,eq⟩
  refine ⟨v,top,mv,?_⟩
  intro w hw mw
  have le := best _ ⟨w,hw,mw,rfl⟩
  have ne : w ≠ n := fun e => mw (e ▸ p.2.1)
  have := lab.positive w (by omega)
  by_cases h : k = (d w).toNat
  · exact .inr ⟨show d v = d w by omega,first _ ⟨hw,mw,h.symm⟩⟩
  exact .inl (show d v < d w by omega)

/-- A tight predecessor can be chosen without requiring the supplied
shortest walk to be simple. Discard final zero-cost loops. -/
theorem last_step {x : Nat} {c : Int} (walk : Walk (relation g) n x c)
    (nonneg : ∀ j, ∀ e ∈ g j, 0 ≤ e.cost) :
    x = n ∨ ∃ y w t, relation g y x w ∧ y ≠ x ∧ Walk (relation g) n y t ∧ t+w ≤ c := by
  have h := walk.snoc_induction (fun v b => Walk (relation g) n v b ∧ (v = n ∨
    ∃ y w t, relation g y v w ∧ y ≠ v ∧ Walk (relation g) n y t ∧ t+w ≤ b))
    ⟨.nil _,.inl rfl⟩ (by
      intro u v a b hyp edge
      refine ⟨hyp.1.append (.one edge),?_⟩
      by_cases ne : u = v
      · subst u
        obtain ⟨j,m⟩ := edge
        have pos : 0 ≤ b := nonneg j _ m
        rcases hyp.2 with h|⟨y,w,t,e,d,p,l⟩
        · exact .inl h
        exact .inr ⟨y,w,t,e,d,p,by omega⟩
      exact .inr ⟨u,b,a,edge,ne,hyp.1,Int.le_refl _⟩)
  exact h.2

theorem from_distances (short : ∀ v, v ≤ n → Shortest (relation g) n v (d v))
    (ends : ∀ j, ∀ e ∈ g j, e.src ≤ n ∧ e.dst ≤ n)
    (nonneg : ∀ j, ∀ e ∈ g j, 0 ≤ e.cost)
    (order : ∀ j, ∀ e ∈ g j, e.cost = 0 → e.src ≤ e.dst) :
    Labels g n d := by
  have pos : ∀ x y w, relation g x y w → 0 ≤ w := by
    rintro x y w ⟨j,m⟩
    exact nonneg j _ m
  have good : ∀ j, ∀ e ∈ g j, d e.dst ≤ d e.src + e.cost := by
    intro j e m
    exact (short e.dst (ends _ _ m).2).2 _ ((short e.src (ends _ _ m).1).1.append
      (.one ⟨j,m⟩))
  refine ⟨Int.le_antisymm ((short n (Nat.le_refl _)).2 _ (.nil _))
    ((short _ (Nat.le_refl _)).1.nonnegative pos),?_,ends,good,?_⟩
  · intro v hv
    have right (x y w) (h : relation g x y w) (z : w = 0) : x ≤ y := by
      obtain ⟨j,m⟩ := h
      exact order _ _ m z
    have all {x y t} (walk : Walk (relation g) x y t) (le : t ≤ 0) : x ≤ y := by
      induction walk with
      | nil => exact Nat.le_refl _
      | step e p ih =>
        have := p.nonnegative pos
        have := pos _ _ _ e
        exact Nat.le_trans (right _ _ _ e (by omega)) (ih (by omega))
    have t := all (short v (by omega)).1
    omega
  · intro v hv
    rcases last_step (short v (by omega)).1 nonneg with h|⟨y,w,t,⟨j,m⟩,ne,q,le⟩
    · omega
    have u := (short y (ends j _ m).1).2 _ q
    have l : d v ≤ d y+w := good j _ m
    have c : 0 ≤ w := nonneg j _ m
    refine ⟨j,_,m,rfl,ne,show d v = d y + w by omega,?_⟩
    by_cases z : w = 0
    · exact .inr ⟨show d y = d v by omega,order _ _ m z⟩
    exact .inl (show d y < d v by omega)

end Diameter.Search
