module
public import Reach.FaceOrder
public import Reach.Sphere

@[expose] public section

/-! Translate a finite Euler map to facial words. The cyclic orders may
be chosen independently as long as they trace the complete stars. -/
namespace Reach.Words
open Flux
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
  {U : List V} {W : List F} {t : F → List E}

theorem interleave (a b c d : List E) :
    (a++b++(c++d)).Perm (a++c++(b++d)) := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_append]
  omega

theorem weave (X : List F) (f g : F → List E) :
    (X.map (fun x => f x ++ g x)).flatten.Perm
      ((X.map f).flatten ++ (X.map g).flatten) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.map_cons,List.flatten_cons]
    exact (ih.append_left _).trans (interleave _ _ _ _)

theorem congruence (X : List F) (f g : F → List E) (h : ∀ x, (f x).Perm (g x)) :
    (X.map f).flatten.Perm (X.map g).flatten := by
  induction X with
  | nil => simp
  | cons a X ih => exact (h a).append ih

variable [DecidableEq F]

theorem once (e : E) (f : F) (nd : W.Nodup) :
    (W.map (fun x => if f = x then [e] else [])).flatten =
      if f ∈ W then [e] else [] := by
  induction W with
  | nil => simp
  | cons a W ih =>
    obtain ⟨miss,k⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.flatten_cons,ih k]
    by_cases eq : f = a
    · subst a; simp [miss]
    · simp [eq]

theorem stars (u : Universe W) (d : Ends F E) (l : List E) :
    (W.map (fun x => star d x l)).flatten.Perm (l++l) := by
  induction l with
  | nil =>
    suffices ∀ t : List F, (t.map (fun x => star d x [])).flatten = [] by
      rw [this]; simp
    intro t
    induction t <;> simp_all [star]
  | cons e l ih =>
    let a := fun x => if (d e).1 = x then [e] else []
    let b := fun x => if (d e).2 = x then [e] else []
    have left := weave W a b
    have j : (W.map a).flatten = [e] := (once e (d e).1 u.unique).trans (ite_eq_left (u.all _))
    have k : (W.map b).flatten = [e] := (once e (d e).2 u.unique).trans (ite_eq_left (u.all _))
    rw [j,k] at left
    have h := weave W (fun x => a x ++ b x) (fun x => star d x l)
    exact (h.trans (left.append ih)).trans (interleave [e] [e] l l)

theorem local_parity (d : Ends F E) (f : F) (L : List E) (s : Signal E) :
    parity (star d f L) s = balance d L s f := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [star,append,append,ih,balance]
    by_cases a : (d e).1 = f <;> by_cases b : (d e).2 = f <;>
      simp [a,b,parity,plus,bit,column,unit,eq_comm (a := f)]

structure Tours (p : Ends V E) (d : Ends F E) (L : List E) (t : F → List E) : Prop where
  trace : ∀ f, ∃ x, Walk p x x (t f)
  edges : ∀ f, (t f).Perm (star d f L)

theorem record (r : Rotation d p L) : ∃ t, Tours p d L t := by
  have claim (f) : ∃ l, (∃ x, Walk p x x l) ∧ l.Perm (star d f L) := by
    obtain ⟨x,l,a,b⟩ := r f
    exact ⟨l,⟨x,a⟩,b⟩
  exact ⟨fun f => Classical.choose (claim f),fun f => (Classical.choose_spec (claim f)).1,
    fun f => (Classical.choose_spec (claim f)).2⟩

variable [DecidableEq V]

theorem as_words (plane : Plane p d L) (u : Universe W) (q : Tours p d L t) :
    Map p L (W.map t) := by
  refine ⟨(congruence W _ _ q.edges).trans (stars u _ _),?_,?_⟩
  · intro w m
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    exact q.trace f
  · intro s h
    apply plane.zero
    funext f
    rw [← local_parity,← perm (q.edges f)]
    exact h _ (List.mem_map.mpr ⟨_,u.all _,rfl⟩)

theorem sphere_words [DecidableEq E] (m : Sphere p d L U W) :
    ∃ t, Tours p d L t ∧ Map p L (W.map t) := by
  obtain ⟨t,a⟩ := record m.boundaries
  exact ⟨t,a,as_words m.plane m.faces a⟩

end Reach.Words
