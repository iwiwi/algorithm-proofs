module
public import Reach.NumberedRoots

@[expose] public section

/-! Store a selected edge at its child vertex, retaining a witness label even on parallel edges. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}

abbrev Options := Tree (List (Nat × Nat))

def uses (T : Options) (x e : Nat) :=
  let L := T.bucket x
  !L.isEmpty && decide ((L.headD (0,0)).2 = e)

def marked (T : Options) (a : Item) := uses T a.1 a.2.2 || uses T a.2.1 a.2.2

structure Selections (d : Ends V E) (L : List E) (v : V → Nat) (u : E → Nat)
    (test : Rel Nat) (on : PredV V) (T : Options) (prev : V → V) (tag : V → E) : Prop where
  sound : ∀ x, on x → tag x ∈ L ∧ joins d (tag x) x (prev x) ∧ test (v x) (v (prev x))
  listed : ∀ x b, uses T (v x) (u b) = true ↔ on x ∧ tag x = b

variable {G : Items} {test : Nat → Nat → Bool} {on : PredV V}

def candidates (G : Items) (test : Nat → Nat → Bool) :=
  G.filter fun a => test a.1 a.2.1

def options (G : Items) (test : Nat → Nat → Bool) : Options :=
  group (candidates G test)

theorem lookup (c : Image d L v u G) (test : Nat → Nat → Bool) (x : V) (b : Nat × Nat) :
    b ∈ (options G test).bucket (v x) ↔ ∃ y e, e ∈ L ∧ joins d e x y ∧
      test (v x) (v y) = true ∧ (v y,u e) = b := by
  rw [options,bucket_mem,candidates,List.mem_filter,c.mem]
  constructor
  · rintro ⟨⟨z,y,e,m,h,a⟩,k⟩
    simp only [Prod.mk.injEq] at a
    have t := c.one a.1
    subst z
    exact ⟨y,e,m,h,by simpa only [←a.2] using k,a.2⟩
  rintro ⟨y,e,m,h,k,rfl⟩
  exact ⟨⟨x,y,e,m,h,rfl⟩,k⟩

theorem choose [Inhabited E] (c : Image d L v u G)
    (active : ∀ x, on x ↔ ∃ y, whole d L x y ∧ test (v x) (v y) = true) :
    ∃ prev tag, Selections d L v u (fun x y => test x y = true) on (options G test) prev tag := by
  let B (x : V) := (options G test).bucket (v x)
  have has (x : V) : on x ↔ (B x).isEmpty = false := by
    rw [active,List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨y,⟨e,m,h⟩,t⟩ a
      have g : (v y,u e) ∈ B x := (lookup c _ _ _).mpr ⟨_,_,m,h,t,rfl⟩
      rw [a] at g; cases g
    intro n
    have p : (B x).headD (0,0) ∈ B x := by cases e : B x <;> simp_all
    obtain ⟨y,e,m,h,t,_⟩ := (lookup c _ _ _).mp p
    exact ⟨_,⟨_,m,h⟩,t⟩
  have witness (x : V) : ∃ a : V × E, on x →
      a.2 ∈ L ∧ joins d a.2 x a.1 ∧ test (v x) (v a.1) = true ∧
      (v a.1,u a.2) = (B x).headD (0,0) := by
    by_cases b : on x
    · have p : (B x).headD (0,0) ∈ B x := by
        have h := (has x).mp b
        cases e : B x with
        | nil => rw [e] at h; contradiction
        | cons => exact .head _
      obtain ⟨y,e,m,h,t,g⟩ := (lookup c _ _ _).mp p
      exact ⟨(y,e),fun _ => ⟨m,h,t,g⟩⟩
    exact ⟨(x,default),fun h => (b h).elim⟩
  obtain ⟨f,w⟩ := Classical.axiomOfChoice witness
  refine ⟨fun x => (f x).1,fun x => (f x).2,
    fun x p => ⟨(w x p).1,(w x p).2.1,(w x p).2.2.1⟩,?_⟩
  intro x a
  change (!((B x).isEmpty) && decide (((B x).headD (0,0)).2 = u a)) = true ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,←has]
  apply and_congr_right
  intro p
  rw [←(w x p).2.2.2]
  exact ⟨fun g => c.distinct g,congrArg _⟩

end Reach.Cotree
