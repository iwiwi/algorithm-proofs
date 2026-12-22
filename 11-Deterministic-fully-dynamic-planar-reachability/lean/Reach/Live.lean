module
public import Reach.Augment

@[expose] public section

/-! A live support has labels from a fixed ambient pool, with
immutable endpoints. Reinsertion produces an extra edge. -/
namespace Reach.Patch
open Flux Decrement
variable {V F E : Type} {p : Ends V E} {L : List E} {w : Nat}

inductive Operation (E : Type)
  | insert (e : E)
  | erase (e : E)

def applyOp (G : PredV E) : Operation E → PredV E
  | .insert e => Free.insert G e
  | .erase e => Free.remove G e

def increment : Operation E → Nat
  | .insert _ => 1
  | .erase _ => 0

structure State (A E : Type) where
  core : A
  live : PredV E
  tree : PredV E
  additions : Nat

abbrev Run (F E : Type) := State (Decrement.State F E) E

def extra (L : List E) (s : Run F E) : PredV E :=
  fun e => s.live e ∧ ¬surviving L s.core e

structure Ready (p : Ends V E) (L : List E) (I : Decrement.State F E → Prop)
    (s : Run F E) : Prop where
  core : I s.core
  kept : sub (surviving L s.core) s.live
  extend : Complete p s.live (Decrement.tree L s.core) s.tree
  few : Budget (extra L s) s.additions

structure Change (s : State F E) (o : Operation E) (z : State F E) : Prop where
  graph : z.live = applyOp s.live o
  count : z.additions = s.additions + increment o
  lose : Budget (fun e => s.tree e ∧ ¬z.tree e) 1
  gain : Budget (fun e => z.tree e ∧ ¬s.tree e) 1

structure Machine (p : Ends V E) (L : List E) (w : Nat)
    (I : Decrement.State F E → Prop) (update : Decrement.State F E → E → Decrement.State F E) :
    Prop where
  fits : ∀ s, I s → Fits p L w s
  advance : ∀ s e, I s → e ∈ L → I (update s e) ∧ Advance L s (update s e) e

variable {I : Decrement.State F E → Prop} {update : Decrement.State F E → E → Decrement.State F E}
    {s : Run F E}

theorem Ready.insert (h : Ready p L I s) (e : E) :
    ∃ z, Ready p L I z ∧ Change s (.insert e) z := by
  obtain ⟨T,q,keep,gain⟩ := add h.extend e
  refine ⟨⟨s.core,Free.insert s.live e,T,s.additions+1⟩,
    ⟨h.core,h.kept.trans (lift_add _ _),q,?_⟩,⟨rfl,rfl,?_,?_⟩⟩
  · have one : Budget (fun x => x = e) 1 := ⟨[e],Nat.le_refl _,fun _ k => List.mem_singleton.mpr k⟩
    apply (h.few.union one).sub (Nat.le_refl _)
    rintro _ ⟨q|q,m⟩
    · exact .inl ⟨q,m⟩
    · exact .inr q
  · exact ⟨[],Nat.zero_le _,fun _ m => False.elim (m.2 (keep _ m.1))⟩
  · exact ⟨[e],Nat.le_refl _,fun x m => List.mem_singleton.mpr ((gain x m.1).resolve_left m.2)⟩

theorem Machine.drop (machine : Machine p L w I update) (h : Ready p L I s) (e : E) :
    ∃ r, I r ∧ surviving L r = Free.remove (surviving L s.core) e ∧
      sub (Free.remove (Decrement.tree L s.core) e) (Decrement.tree L r) ∧
      Budget (fun g => Decrement.tree L r g ∧ ¬Decrement.tree L s.core g) 1 := by
  by_cases m : e ∈ L
  · obtain ⟨r,b⟩ := machine.advance s.core e h.core m
    refine ⟨_,r,?_,?_,b.gains⟩
    · funext x
      apply propext
      simp [surviving,b.deleted,Free.remove,Free.insert,and_assoc]
    · exact fun g k => Classical.byContradiction (fun bad => k.2 (b.lost g k.1 bad))
  · refine ⟨_,h.core,?_,drop_sub _ _,⟨[],Nat.zero_le _,fun _ k => False.elim (k.2 k.1)⟩⟩
    funext g
    exact propext ⟨fun v => ⟨v,fun q => m (q ▸ v.1)⟩,fun v => v.1⟩

theorem Machine.erase (machine : Machine p L w I update) (h : Ready p L I s) (e : E) :
    ∃ z, Ready p L I z ∧ Change s (.erase e) z := by
  obtain ⟨r,v,b,k,c⟩ := machine.drop h e
  have fit := machine.fits _ v
  have old := machine.fits _ h.core
  have miss : sub (surviving L r) (Free.remove s.live e) := by
    rw [b]; exact fun x m => ⟨h.kept x m.1,m.2⟩
  have inc : sub (Decrement.tree L r) (Free.remove s.live e) :=
    fun g m => miss g (fit.2.1 g m)
  have span : spans p (Decrement.tree L s.core) (Decrement.tree L r) := by
    intro g m
    have z := fit.2.1 g m
    rw [b] at z
    exact old.2.2.1 g z.1
  obtain ⟨T,q⟩ := cut h.extend fit.1 k inc span c
  refine ⟨⟨r,Free.remove s.live e,T,s.additions⟩,⟨v,miss,q.valid,?_⟩,⟨rfl,rfl,?_,q.adds⟩⟩
  · apply h.few.sub (Nat.le_refl _)
    rintro g ⟨⟨a,t⟩,n⟩
    change ¬surviving L r g at n
    rw [b] at n
    exact ⟨a,fun u => n ⟨u,t⟩⟩
  · exact ⟨[e],Nat.le_refl _,fun g m => List.mem_singleton.mpr
      (Classical.byContradiction (fun n => m.2 (q.stays _ ⟨m.1,n⟩)))⟩

end Reach.Patch
