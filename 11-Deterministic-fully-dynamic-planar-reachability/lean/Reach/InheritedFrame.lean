module
public import Reach.ConfinedCuts

@[expose] public section

/-! With the same two pole labels, a tight envelope has exactly the same hierarchy strictly below it. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {K : PredV E}

theorem compose_rim (u : A ⊑ C) (v : C ⊑ J) :
    rim p J A = rim p C A ⋓ (touch p A ⋒ rim p J C) := by
  funext x; apply propext
  constructor
  · rintro ⟨i,⟨e,⟨h,o⟩,w⟩⟩
    by_cases b : C e
    · exact .inl ⟨i,e,⟨b,o⟩,w⟩
    exact .inr ⟨i,touch_sub u _ i,e,⟨h,b⟩,w⟩
  rintro (⟨i,e,⟨m,n⟩,t⟩|⟨i,_,e,⟨m,n⟩,t⟩)
  · exact ⟨i,e,⟨v _ m,n⟩,t⟩
  exact ⟨i,e,⟨m,fun z => n (u _ z)⟩,t⟩

structure Frame (p : E → PredV V) (J K : PredV E) (k : Nat) (C : PredV E) : Prop where
  old : Tight p J k C
  new : Tight p K k C
  same : rim p J C = rim p K C
  before : joined p J k
  after : joined p K k

variable (f : Frame p J K k C)
include f

theorem Frame.sym : Frame p K J k C := ⟨f.new,f.old,f.same.symm,f.after,f.before⟩

theorem Frame.border (u : A ⊑ C) : rim p J A = rim p K A := by
  rw [compose_rim u f.old.le,compose_rim u f.new.le,f.same]

theorem Frame.keep (u : A ⊑ C) (v : Tight p J k A) : Tight p K k A :=
  ⟨⟨u.trans f.new.le,v.inside,(between (C:=K) u).nonempty f.new.outside⟩,by
    rw [order,←f.border u]; exact v.low⟩

theorem Frame.protect [Listed V] (u : A ⊏ C) (v : strongSide p J k A) :
    strongSide p K k A := by
  apply internal_strong f.after u f.new (f.keep u.le v.1)
  intro D d e
  exact v.nested (f.sym.keep d e) u.le d f.old.outside

theorem Frame.persists [Listed V] (u : A ⊏ C) :
    strongSide p J k A ↔ strongSide p K k A :=
  ⟨f.protect u,f.sym.protect u⟩

theorem Frame.child [Listed V] (u : A ⊑ C) (v : Child p J k A B) : Child p K k A B := by
  refine ⟨f.protect (v.below.right u) v.solid,v.below,?_⟩
  intro D h i j
  exact v.close _ h (f.sym.protect (j.right u) i) j

theorem Frame.same_children [Listed V] (u : A ⊑ C) : Child p J k A = Child p K k A :=
  funext fun _ => propext ⟨f.child u,f.sym.child u⟩

end Reach.Sep
