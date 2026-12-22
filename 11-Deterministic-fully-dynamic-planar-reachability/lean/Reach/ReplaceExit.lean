module
public import Reach.Enlarge

@[expose] public section

/-! Each old exit pays for at most one new exit, with the sole-exit
exception handled by the quotient leaf lemma. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def pay (p : Ends V E) (K L : List E) (e : E) (R : PredV V)
    (B : V → VertexTree V) (m : PredV E) (b : Bool) (f g : E) :=
  ∃ x y, leaves p K R f x y ∧ bankOf p K e x = b ∧
    ((¬ m f ∧ f = g) ∨ (m f ∧ g ∈ exits p L B y ∧ g ≠ f))

namespace Frame
variable (h : Frame p K e R L B k) (r : Region p K e R)
include h r

theorem pays (z : facing p K e (enlarge p K R B m) b₀ g) :
    ∃ f, facing p K e R b₀ f ∧ pay p K L e R B m b₀ f g := by
  obtain ⟨u,v,l,t⟩ := z
  have o := l.2.2.2
  rcases l.2.2.1 with a|⟨f,x,y,w,q,b⟩
  · have c : leaves p K R g u v := ⟨l.1,l.2.1,a,fun d => o (.inl d)⟩
    exact ⟨g,⟨_,_,c,t⟩,_,_,c,t,.inl ⟨fun n => o (entered h.parts c n),rfl⟩⟩
  have eq := (r.same_bank w).trans ((h.external r w.2.2.2 b).2.trans t)
  have ne : g ≠ e := by
    rintro rfl
    exact l.off ⟨.inl r.ends.1,.inl r.ends.2⟩
  have d : g ≠ f := by
    rintro rfl
    apply l.off
    have z : enlarge p K R B m x := .inl w.2.2.1
    have z' := entered h.parts w q
    rcases w.2.1 with j|j <;> rw [j]
    · exact ⟨z,z'⟩
    exact ⟨z',z⟩
  refine ⟨f,⟨_,_,w,eq⟩,_,_,w,eq,.inr ⟨q,(in_exits h.parts).mpr ⟨h.ver.rest g l.1 ne,?_⟩,d⟩⟩
  have out : cell B y v ≠ true := fun b' => o (.inr ⟨_,_,_,w,q,b'⟩)
  unfold cut
  rcases l.2.1 with j|j <;> rw [j] <;> simp [b,out]

theorem one_or_all (a : selection p L B m) (b : Bool) (f : E) :
    Budget (pay p K L e R B m b f) 1 ∨
    (Budget (pay p K L e R B m b f) 2 ∧ ∀ g, facing p K e R b g → f = g) := by
  by_cases c : facing p K e R b f
  · obtain ⟨x,y,l,rfl⟩ := c
    by_cases q : m f
    · have d := h.degree_cost r l a q
      have z := less_one (h.outPair r l).2
      have sub : ∀ g, pay p K L e R B m (bankOf p K e x) f g →
          g ∈ exits p L B y ∧ g ≠ f := by
        rintro g ⟨u,v,t,_,m⟩
        rw [(l.unique t).2]
        exact (m.resolve_left (fun n => n.1 q)).2
      by_cases w : qdeg p L B (rep B x) ≤ 1
      · right
        refine ⟨z.sub ?_ sub,fun _ u => h.last_only r l w u⟩
        change qdeg p L B (rep B y) - 1 ≤ 2
        omega
      left
      apply z.sub _ sub
      change qdeg p L B (rep B y) - 1 ≤ 1
      omega
    left
    refine ⟨[f],Nat.le_refl _,?_⟩
    rintro g ⟨_,_,_,_,m⟩
    exact List.mem_singleton.mpr (m.resolve_right (fun v => q v.1)).2.symm
  left
  refine ⟨[],Nat.zero_le _,?_⟩
  rintro g ⟨x,y,l,z,_⟩
  exact (c ⟨_,_,l,z⟩).elim

theorem grow (a : selection p L B m) : Region p K e (enlarge p K R B m) := by
  refine ⟨r.edge,fun b => .inl (r.mark b),fun _ t => h.walk r t,?_⟩
  intro b
  by_cases u : ∀ f, Budget (pay p K L e R B m b f) 1
  · exact (neighborhood (r.few b) _ u).sub (Nat.le_refl _) (fun _ t => h.pays r t)
  obtain ⟨f,d⟩ := Classical.not_forall.mp u
  obtain ⟨l,o⟩ := (h.one_or_all r a b f).resolve_left d
  apply l.sub (Nat.le_refl _)
  intro g t
  obtain ⟨v,w,q⟩ := h.pays r t
  rw [o v w]; exact q

end Frame
end Reach.Pairs
