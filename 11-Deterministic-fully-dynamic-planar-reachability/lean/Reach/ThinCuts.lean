module
public import Reach.SparseStrip

@[expose] public section

/-! Trim four long root paths to the only strip that can contain a heavy connected set. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v w : V} {i a b R : Nat} {P Q : PredV V}
    {A : PredV E} {p : E → V}

theorem Band.all (bnd : Band d R i a b) (s : both G) (l : lip G d) (reg : region G P)
    (far : away P (mark G d R i)) (m : P u) (e : strip d a b u) (n : P v) :
    strip d a b v := by
  have q := reg _ _ m n
  clear n
  induction q with
  | nil => exact e
  | step _ j ih => exact bnd.stay s l j.2.2 ih (far _ j.2.1)

theorem Span.raised (h : Span G T r d) (p : Path T u v) :
    u=v ∨ d u < d v := by
  induction p with
  | nil => exact .inl rfl
  | step _ e ih =>
    have l := h.tree.strict _ _ e
    exact .inr (ih.elim (fun t => t.symm ▸ l) (fun t => Nat.lt_trans t l))

theorem Span.ray_depth (h : Span G T r d) (p : Path T u w) (q : Path T v w)
    (e : d u = d v) : u=v := by
  rcases ancestors h.tree p q with k|k
  · exact (h.raised k).resolve_right (by omega)
  exact ((h.raised k).resolve_right (by omega)).symm

theorem Band.thin [Listed V] (bnd : Band d R i a b) (h : Span G T r d) (w : V) :
    size (fun x => Path T x w ∧ strip d a b x) ≤ R := by
  have l := bnd.width
  let F := fun j x => Path T x w ∧ strip d a b x ∧ d x = j + a
  have k := many_fibers (k:=1) F (List.range R) fun _ _ =>
    size_solo (fun _ _ p q => h.ray_depth p.1 q.1 (p.2.2.trans q.2.2.symm))
  rw [List.length_range,Nat.mul_one] at k
  refine Nat.le_trans (size_mono ?_) k
  rintro x ⟨p,t,z⟩
  exact ⟨d x - a,List.mem_range.mpr (by omega),p,⟨t,z⟩,by omega⟩

theorem Band.clipped [Listed V] (bnd : Band d R i a b) (h : Span G T r d) (L : List V) :
    size (bundle T L ⋒ strip d a b) ≤ L.length*R := by
  have k := many_fibers (fun w x => Path T x w ∧ strip d a b x) L
    (fun w _ => bnd.thin h w)
  refine Nat.le_trans (size_mono ?_) k
  rintro x ⟨⟨w,m,t⟩,b⟩; exact ⟨w,m,t,b⟩

variable [Listed E] [Listed V]

theorem strip_separator (c : Drawing G) (s : both G) (l : linked G) (pos : 0 < R)
    (live : ∀ e, A e → endAt G (p e)) :
    ∃ Z, balanced G A p Z ∧ size Z ≤ size (endAt G) / R + 4*R := by
  obtain ⟨z⟩ := c.dart
  obtain ⟨T,d,h,u⟩ := distance_tree s l (c.present z)
  obtain ⟨L,f,_,q⟩ := four_paths c h live
  obtain ⟨i,t,k⟩ := sparse_boundary G d pos
  let M := mark G d R i
  have cost : size M ≤ size (endAt G) / R := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rwa [Nat.mul_comm]
  by_cases y : balanced G A p M
  · exact ⟨M,y,by omega⟩
  obtain ⟨P,y⟩ := Classical.not_forall.mp y
  obtain ⟨reg,y⟩ := Classical.not_imp.mp y
  obtain ⟨far,big⟩ := Classical.not_imp.mp y
  obtain ⟨e,g,j⟩ : ∃ e, A e ∧ P (p e) := by
    apply Classical.byContradiction
    intro v
    have w : mass A p P = 0 := count_zero v
    exact big (by unfold light; simp [w])
  obtain ⟨a,b,dry,jj⟩ := strip_of d (p e) t (fun eq => far _ j ⟨live _ g,eq⟩)
  let C := bundle T L ⋒ strip d a b
  have w : size C ≤ 4*R := f ▸ dry.clipped h L
  refine ⟨M ⋓ C,?_,Nat.le_trans (merge_bound M C) (Nat.add_le_add cost w)⟩
  intro Q good avoid
  apply Classical.byContradiction
  intro wide
  obtain ⟨x,m,n⟩ := heavy_meet big wide
  have r := dry.all s u reg far j jj m
  apply wide
  apply q Q good
  intro v l₁ l₂
  have d' := dry.all s u good (fun v n t => avoid _ n (.inl t)) n r l₁
  exact avoid v l₁ (.inr ⟨l₂,d'⟩)

end Reach.Paths
