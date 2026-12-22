module
public import Reach.StampCost

@[expose] public section

/-! The computed edge bits give an actual connected hierarchy input and a common small reserve. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}

structure Planted (p : Ends V E) (L : List E) (u : E → Nat) (T : Tags) (R m : Nat) : Prop where
  acyclic : Decrement.Acyclic p (branch T u)
  span : ∀ x y, Path (links p (branch T u)) x y
  reserve : ∃ B : List E, R*B.length ≤ m ∧ red T u = (· ∈ B) ∧
    Decrement.Joint p L B (branch T u) (1+2*R)

theorem planted [DecidableEq V] [DecidableEq E] [DecidableEq F] [Nonempty E] {S : Sheet}
    (h : Table p r u v j S) (s : Sphere p d L U W) (o : Orders p d r)
    (all : ∀ e, e ∈ L) (cub : Cubic p L) (pos : 0 < R) :
    Planted p L u (tags S R) R S.length := by
  letI : Inhabited E := ⟨Classical.choice ‹Nonempty E›⟩
  obtain ⟨B,a,l,st,g,k,m,t,b⟩ := h.decisions s o all cub pos
  obtain ⟨f,z,w⟩ := h.dual_names s o all
  obtain ⟨A,q,e⟩ := h.face_ids s z w
  have n : W.length ≤ S.length := by
    rw [full_size s.faces q,←List.length_map (f:=f),←e]
    simpa [graph] using face_length (graph S)
  constructor
  · rw [t]; exact Decrement.forest g s
  · rw [t]; exact Thirds.span_extend s.connected (fun e j => Decrement.spanning g s e ⟨j,k e⟩)
  exact ⟨B,Nat.le_trans m n,b,by rw [t]; exact g.joint s k⟩

theorem Planted.pool [DecidableEq V] {T : Tags} {m : Nat} {K : List E}
    (h : Planted p L u T R m) (a : Universe U) (b : Cubic p L) (k : K.Nodup)
    (all : ∀ e, e ∈ L) (sel : ∀ e, e ∈ K ↔ branch T u e) :
    Pairs.Pool p K U := by
  have e : Pairs.member K = branch T u := funext fun x => propext (sel x)
  have t : Decrement.Acyclic p (Pairs.member K) := by rw [e]; exact h.acyclic
  refine ⟨a,k,t,fun x => ?_⟩
  have z : ∀ i ∈ K, (p i).1 ≠ (p i).2 := by
    intro i m y
    exact t _ m (by rw [y]; exact .nil)
  apply Nat.le_trans _ (b x)
  apply list_le (Pairs.label_nd k z _)
  intro i q
  exact (star_mem _ _ _ _).mpr ⟨all _,((star_mem _ _ _ _).mp q).2⟩

end Reach.Foil
