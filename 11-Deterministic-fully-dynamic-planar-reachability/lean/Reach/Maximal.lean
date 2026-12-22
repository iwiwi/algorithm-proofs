module
public import Reach.AdvanceHigh

@[expose] public section

/-! A matching is represented by its set of original forest edge
names. Maximal completion always preserves the requested pairs. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

def covered (p : Ends V E) (m : PredV E) (x : V) := ∃ e, m e ∧ meets p e x
def eligible (p : Ends V E) (t : PredV E) (d : V → Nat) (e : E) :=
  t e ∧ d (p e).1+d (p e).2 ≤ 4
def blocked (p : Ends V E) (m : PredV E) (e : E) :=
  covered p m (p e).1 ∨ covered p m (p e).2

structure Matching (p : Ends V E) (t : PredV E) (d : V → Nat) (m : PredV E) : Prop where
  good : ∀ e, m e → eligible p t d e
  apart : ∀ x e f, m e → m f → meets p e x → meets p f x → e = f

structure Maximal (p : Ends V E) (t : PredV E) (d : V → Nat) (m : PredV E)
    : Prop extends Matching p t d m where
  maximal : ∀ e, eligible p t d e → blocked p m e

def extendsOn (m n : PredV E) := ∀ e, m e → n e

theorem stop (h : covered p m x) (a : meets p e x) : blocked p m e := by
  rcases a with rfl|rfl
  · exact .inl h
  exact .inr h

theorem locked (g : extendsOn m n) (h : blocked p m e) : blocked p n e :=
  h.imp (fun ⟨f,l,a⟩ => ⟨_,g f l,a⟩) (fun ⟨f,l,a⟩ => ⟨_,g f l,a⟩)

theorem Matching.add (r : Matching p t d m) (q : eligible p t d e)
    (k : ¬blocked p m e) : Matching p t d (Free.insert m e) := by
  constructor
  · rintro a (h|rfl)
    · exact r.good _ h
    exact q
  rintro x a b (u|rfl) (v|rfl) h g
  · exact r.apart _ _ _ u v h g
  · exact (k (stop ⟨_,u,h⟩ g)).elim
  · exact (k (stop ⟨_,v,g⟩ h)).elim
  rfl

theorem complete (r : Matching p t d m) (L : List E) :
    ∃ n, Matching p t d n ∧ extendsOn m n ∧
      ∀ e, e ∈ L → eligible p t d e → blocked p n e := by
  induction L generalizing m with
  | nil => exact ⟨m,r,fun _ h => h,fun _ h => by contradiction⟩
  | cons e l ih =>
    by_cases a : eligible p t d e → blocked p m e
    · obtain ⟨n,k,g,c⟩ := ih r
      refine ⟨n,k,g,?_⟩
      intro f h u
      rcases List.mem_cons.mp h with rfl|v
      · exact locked g (a u)
      exact c _ v u
    obtain ⟨q,f⟩ := Classical.not_imp.mp a
    obtain ⟨n,k,g,c⟩ := ih (r.add q f)
    refine ⟨n,k,fun _ h => g _ (.inl h),?_⟩
    intro b x u
    rcases List.mem_cons.mp x with rfl|v
    · exact .inl ⟨_,g _ (.inr rfl),.inl rfl⟩
    exact c _ v u

theorem choose (r : Matching p t d m) (all : ∀ e, t e → e ∈ L) :
    ∃ n, Maximal p t d n ∧ extendsOn m n := by
  obtain ⟨n,k,g,c⟩ := complete r L
  exact ⟨_,⟨k,fun e h => c _ (all e h.1) h⟩,g⟩

theorem empty (p : Ends V E) (t : PredV E) (d : V → Nat) :
    Matching p t d (fun _ => False) :=
  ⟨fun _ h => h.elim,fun _ _ _ h => h.elim⟩

theorem Maximal.compete (r : Maximal p t d m)
    (g : t e) (l : ¬covered p m (p e).1) (k : ¬covered p m (p e).2) :
    4 < d (p e).1+d (p e).2 :=
  Nat.lt_of_not_ge (fun u => (r.maximal e ⟨g,u⟩).elim l k)

end Reach.Pairs
