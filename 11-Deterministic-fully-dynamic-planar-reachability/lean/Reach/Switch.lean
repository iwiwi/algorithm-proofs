module
public import Reach.Pack

@[expose] public section

/-! Fully dynamic completion of an arbitrary deletion law. A state
retains old surviving and tree edge sets and maintains a maximal
acyclic extension on the live support. -/
namespace Reach.Patch
open Flux
variable {V E : Type} {p : Ends V E} {S A O : PredV E} {w n : Nat}

abbrev Test (E : Type) := PredV E → PredV E → Prop
abbrev Live (E : Type) := State (PredV E × PredV E) E

structure Rule (p : Ends V E) (w : Nat) (test : Test E) : Prop where
  safe : ∀ A O, test A O → Layer p w A O
  remove : ∀ A O e, test A O → A e → ∃ N, test (Free.remove A e) N ∧ Loss O N e

def extras (s : Live E) : PredV E := fun e => s.live e ∧ ¬s.core.1 e

structure Tracks (p : Ends V E) (test : Test E) (s : Live E) : Prop where
  ok : test s.core.1 s.core.2
  keep : sub s.core.1 s.live
  forest : Complete p s.live s.core.2 s.tree
  few : Budget (extras s) s.additions

namespace Rule
variable {test : Test E} {s : Live E} (rule : Rule p w test)
include rule

theorem stop (t : test A O) (e : E) : ∃ N, test (Free.remove A e) N ∧ Loss O N e := by
  by_cases m : A e
  · exact rule.remove _ _ e t m
  · have eq : Free.remove A e = A := by
      funext f
      exact propext ⟨fun q => q.1,fun q => ⟨q,fun k => m (k ▸ q)⟩⟩
    rw [eq]
    exact ⟨O,t,drop_sub _ _,⟨[],Nat.zero_le _,fun _ k => False.elim (k.2 k.1)⟩⟩

theorem spanning (t : Tracks p test s) : Managed p w s := by
  refine ⟨t.forest.usingGraph,t.forest.acyclic,t.forest.covers,?_⟩
  intro a k b
  have old : Budget (fun e => s.core.2 e ∧ Boundary.cut p a e) k :=
    b.sub (Nat.le_refl _) (fun _ r => ⟨t.forest.keep _ r.1,r.2⟩)
  exact (((rule.safe _ _ t.ok).width a k old).union t.few).sub (Nat.le_refl _)
    (fun e r => (Classical.em (s.core.1 e)).imp (fun u => ⟨u,r.2⟩) (fun u => ⟨r.1,u⟩))

theorem erase (t : Tracks p test s) (e : E) :
    ∃ z, Tracks p test z ∧ Change s (.erase e) z := by
  obtain ⟨N,n,h⟩ := rule.stop t.ok e
  have new := rule.safe _ _ n
  have sub' : sub (Free.remove s.core.1 e) (Free.remove s.live e) :=
    fun g m => ⟨t.keep _ m.1,m.2⟩
  have spans' : spans p s.core.2 N :=
    fun g m => (rule.safe _ _ t.ok).full _ (new.selected _ m).1
  obtain ⟨T,q⟩ := cut t.forest new.acyclic h.stays (new.selected.trans sub') spans' h.gains
  refine ⟨⟨(Free.remove s.core.1 e,N),Free.remove s.live e,T,s.additions⟩,
    ⟨n,sub',q.valid,?_⟩,⟨rfl,rfl,?_,q.adds⟩⟩
  · exact t.few.sub (Nat.le_refl _) (fun _ m => ⟨m.1.1,fun g => m.2 ⟨g,m.1.2⟩⟩)
  · exact ⟨[e],Nat.le_refl _,fun g m => List.mem_singleton.mpr
      (Classical.byContradiction (fun h => m.2 (q.stays _ ⟨m.1,h⟩)))⟩

omit rule in
theorem insert (t : Tracks p test s) (e : E) :
    ∃ z, Tracks p test z ∧ Change s (.insert e) z := by
  obtain ⟨T,q,inc,u⟩ := add t.forest e
  refine ⟨⟨s.core,Free.insert s.live e,T,s.additions+1⟩,
    ⟨t.ok,t.keep.trans (lift_add _ _),q,?_⟩,⟨rfl,rfl,?_,?_⟩⟩
  · have one : Budget (fun x => x = e) 1 := ⟨[e],Nat.le_refl _,fun _ k => List.mem_singleton.mpr k⟩
    exact (t.few.union one).sub (Nat.le_refl _) (fun _ m => m.1.imp (fun v => ⟨v,m.2⟩) id)
  · exact ⟨[],Nat.zero_le _,fun _ m => False.elim (m.2 (inc _ m.1))⟩
  · exact ⟨[e],Nat.le_refl _,fun x m => List.mem_singleton.mpr ((u x m.1).resolve_left m.2)⟩

theorem next (s : Live E) (o : Operation E) :
    ∃ z, Tracks p test s → Tracks p test z ∧ Change s o z := by
  by_cases h : Tracks p test s
  · have x : ∃ z, Tracks p test z ∧ Change s o z := by
      cases o
      · exact insert h _
      · exact rule.erase h _
    obtain ⟨z,t⟩ := x
    exact ⟨_,fun _ => t⟩
  exact ⟨s,fun j => False.elim (h j)⟩

theorem start (t : test A O) : Tracks p test ⟨(A,O),A,O,0⟩ := by
  have h := rule.safe _ _ t
  exact ⟨t,fun _ e => e,⟨fun _ e => e,h.selected,h.acyclic,h.full⟩,
    ⟨[],Nat.le_refl _,fun _ e => False.elim (e.2 e.1)⟩⟩

end Rule
end Reach.Patch
