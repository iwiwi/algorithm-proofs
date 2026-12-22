module
public import Reach.FreeSlot

@[expose] public section

/-! At most three assigned places per named vertex irrespective
of the vertex names elsewhere. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

abbrev Places := Nat × Nat → Option Nat

structure Valid (T : Places) : Prop where
  small : ∀ v z, T v = some z → z < 3
  apart : ∀ v w z, v.1 = w.1 → T v = some z → T w = some z → v = w

structure Assigned (p : Ends V E) (g : Dart E → Nat) : Prop where
  small : ∀ x, g x < 3
  inj : ∀ x y, site p x = site p y → g x = g y → x = y

def covers (T : Places) (p : Ends V E) (a : V → Nat) (g : Dart E → Nat) :=
  ∀ x, T (key p a x) = some (g x)

def preserves (T : Places) (p : Ends V E) (a : V → Nat) (g : Dart E → Nat) :=
  ∀ x z, T (key p a x) = some z → g x = z

def respects (p : Ends V E) (q : Ends Y J) (a : V → Nat) (b : Y → Nat)
    (g : Dart E → Nat) (h : Dart J → Nat) :=
  ∀ x y, key p a x = key q b y → h y = g x

variable {T : Places} {g : Dart E → Nat} {h : Dart J → Nat}

theorem complies (old : covers T p a g) (new : preserves T q b h) :
    respects p q a b g h := by
  intro x y k
  exact new y _ (k ▸ old x)

theorem empty_valid : Valid (fun _ => none) :=
  ⟨fun _ _ x => by contradiction,fun _ _ _ _ x => by contradiction⟩

theorem assign [DecidableEq V] {L : List E}
    (old : Valid T) (i : Inject a) (g : Ports.Simple p)
    (sub : Cubic p L) (all : ∀ e, e ∈ L) :
    ∃ f, Assigned p f ∧ preserves T p a f := by
  let prior (x : Dart E) := (T (key p a x)).getD 0
  let saved (x : Dart E) := ∃ z, T (key p a x) = some z
  have carried (x : Dart E) (m : saved x) : T (key p a x) = some (prior x) := by
    obtain ⟨z,k⟩ := m
    simp [prior,k]
  have build (v : V) : ∃ f, Slots (blockAt p L v) f 3 ∧
      ∀ x, x ∈ blockAt p L v → saved x → f x = prior x := by
    apply slots_complete
    · exact Nat.le_trans (Nat.le_of_eq (star_size p v L)) (sub v)
    · exact fun x _ m => old.small _ _ (carried x m)
    intro x l m y n e eq
    have same : site p x = site p y := (of_decide_eq_true (List.mem_filter.mp l).2).trans
      (of_decide_eq_true (List.mem_filter.mp n).2).symm
    exact key_inj i g (old.apart _ _ _ (congrArg a same) (carried x m)
      (by rw [eq]; exact carried y e))
  let f := fun v => Classical.choose (build v)
  have ok (v) : Slots (blockAt p L v) (f v) 3 ∧
      ∀ x, x ∈ blockAt p L v → saved x → f v x = prior x := Classical.choose_spec (build v)
  have hit (x : Dart E) : x ∈ blockAt p L (site p x) :=
    List.mem_filter.mpr ⟨all_slots all x,decide_eq_true rfl⟩
  refine ⟨fun x => f (site p x) x,⟨fun x => (ok _).1.small _ (hit x),?_⟩,?_⟩
  · intro x y m s
    rw [m] at s
    exact (ok _).1.inj _ (m ▸ hit x) _ (hit y) s
  intro x z l
  exact ((ok _).2 x (hit x) ⟨_,l⟩).trans (by simp [prior,l])

theorem encode (i : Inject a) (s : Ports.Simple p) (z : Assigned p g) :
    ∃ T : Places, Valid T ∧ covers T p a g := by
  classical
  let T := fun u => if h : ∃ x, key p a x = u then some (g (Classical.choose h)) else none
  have read (x) : T (key p a x) = some (g x) := by
    have m : ∃ y, key p a y = key p a x := ⟨_,rfl⟩
    unfold T
    rw [dite_eq_left m,key_inj i s (Classical.choose_spec m)]
  have recover (u v) (h : T u = some v) : ∃ x, key p a x = u ∧ g x = v := by
    unfold T at h
    split at h
    · rename_i t; exact ⟨_,Classical.choose_spec t,Option.some.inj h⟩
    contradiction
  refine ⟨T,⟨?_,?_⟩,read⟩
  · intro u v m
    obtain ⟨x,_,rfl⟩ := recover _ _ m
    exact z.small x
  · intro u v k m l n
    obtain ⟨x,rfl,rfl⟩ := recover _ _ l
    obtain ⟨y,rfl,e⟩ := recover _ _ n
    exact congrArg _ (z.inj _ _ (i m) e.symm)

end Reach.Naming
