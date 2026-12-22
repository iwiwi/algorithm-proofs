module
public import Reach.ForestOps

@[expose] public section

/-! Extend a changing old forest by current new edges. If an old
tree reports a replacement it always takes precedence. Only when
no such replacement occurs is a search among extra edges needed. -/
namespace Reach.Patch
open Flux Decrement
variable {V E : Type} {p : Ends V E} {T O N G H : PredV E} {e f : E}

structure Complete (p : Ends V E) (G O T : PredV E) : Prop where
  keep : sub O T
  usingGraph : sub T G
  acyclic : Acyclic p T
  covers : spans p T G

structure AfterCut (p : Ends V E) (G O T : PredV E) (e : E) (N : PredV E) : Prop where
  valid : Complete p (Free.remove G e) O N
  stays : sub (Free.remove T e) N
  adds : Budget (fun f => N f ∧ ¬T f) 1

theorem replace_valid (h : Complete p G O T) (gf : G f) (q : ¬linked p (Free.remove T e) f)
    (neq : f ≠ e) {S : PredV E} (part : sub S (Free.insert (Free.remove T e) f)) :
    AfterCut p G S T e (Free.insert (Free.remove T e) f) := by
  have keep := lift_add (Free.remove T e) f
  have a := (drop_sub T e).acyclic h.acyclic
  have spans' := (recover (h.covers f gf) q keep (contains (.inr rfl))).2.trans h.covers
  refine ⟨⟨part,?_,acyclic_add a q,fun g t => spans' g t.1⟩,keep,
    ⟨[f],Nat.le_refl _,?_⟩⟩
  · rintro x (⟨m,n⟩|rfl)
    · exact ⟨h.usingGraph x m,n⟩
    · exact ⟨gf,neq⟩
  · rintro x ⟨m,n⟩
    exact List.mem_singleton.mpr (m.resolve_left (fun u => n u.1))

theorem mandatory (h : Complete p G O T) (q : linked p O f) (a : Acyclic p N)
    (keep : sub (Free.remove O e) N) (nf : N f) (fresh : ¬O f) :
    ¬linked p (Free.remove T e) f := by
  have sub' : sub (Free.remove O e) (Free.remove N f) :=
    fun g k => ⟨keep g k,fun eq => fresh (eq ▸ k.1)⟩
  have off : ¬linked p (Free.remove O e) f := fun r => a f nf (sub'.path r)
  have align : sub (Free.remove O e) (Free.remove T e) := fun g k => ⟨h.keep g k.1,k.2⟩
  intro b
  obtain ⟨old,joins⟩ := recover q off align b
  exact h.acyclic e (h.keep _ old) (joins e old)

theorem only {S : PredV E} (b : Budget S 1) (r : S f) (u : S e) : e = f := by
  obtain ⟨l,k,z⟩ := b
  cases l with
  | nil => exact nomatch z _ u
  | cons x l =>
    have eq : l = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at k; omega)
    subst l
    exact (List.mem_singleton.mp (z _ u)).trans (List.mem_singleton.mp (z _ r)).symm

theorem cut (h : Complete p G O T) (a : Acyclic p N)
    (keep : sub (Free.remove O e) N) (ok : sub N (Free.remove G e))
    (old : spans p O N) (new : Budget (fun f => N f ∧ ¬O f) 1) :
    ∃ S, AfterCut p G N T e S := by
  by_cases must : ∃ f, N f ∧ ¬O f
  · obtain ⟨f,m,u⟩ := must
    obtain ⟨l,k⟩ := ok f m
    have off := mandatory h (old f m) a keep m u
    refine ⟨_,replace_valid h l off k ?_⟩
    intro g z
    by_cases b : O g
    · exact .inl ⟨h.keep _ b,(ok _ z).2⟩
    exact .inr (only new ⟨m,u⟩ ⟨z,b⟩)
  have inc : sub N (Free.remove T e) := fun g z =>
    ⟨h.keep _ (Classical.byContradiction (fun c => must ⟨g,z,c⟩)),(ok _ z).2⟩
  by_cases spans' : spans p (Free.remove T e) (Free.remove G e)
  · exact ⟨_,⟨⟨inc,fun g m => ⟨h.usingGraph _ m.1,m.2⟩,(drop_sub T e).acyclic h.acyclic,spans'⟩,
      fun _ t => t,⟨[],Nat.zero_le _,fun _ t => False.elim (t.2 t.1.1)⟩⟩⟩
  obtain ⟨f,v⟩ := Classical.not_forall.mp spans'
  obtain ⟨⟨u,k⟩,w⟩ := Classical.not_imp.mp v
  exact ⟨_,replace_valid h u w k (inc.trans (lift_add _ _))⟩

theorem add (h : Complete p G O T) (e : E) :
    ∃ S, Complete p (Free.insert G e) O S ∧ sub T S ∧ sub S (Free.insert T e) := by
  by_cases q : linked p T e
  · exact ⟨_,⟨h.keep,h.usingGraph.trans (lift_add G e),h.acyclic,by
      rintro f (m|rfl)
      · exact h.covers f m
      · exact q⟩,fun _ t => t,lift_add T e⟩
  refine ⟨_,⟨h.keep.trans (lift_add T e),fun _ t => t.imp (h.usingGraph _) id,
      acyclic_add h.acyclic q,?_⟩,lift_add T e,fun _ t => t⟩
  rintro f (m|rfl)
  · exact (lift_add _ _).path (h.covers _ m)
  · exact contains (.inr rfl)

end Reach.Patch
