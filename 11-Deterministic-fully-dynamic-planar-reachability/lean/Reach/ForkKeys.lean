module
public import Reach.ForkSigns

@[expose] public section

/-! A deterministic comparison key per branch, output with a dictionary of the leaf signs used to compute it. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}

noncomputable section
def rankKey (T : Tree Bool) (a : Row) : Key := (Hub.sign T (focus a), hi a.1, lo a.1)

abbrev Solution := Tree Bool × List (Nat × Key)

def solveRows (R : List Row) (L : List Leaf) : Solution :=
  let T := resolve R L
  (T,R.map fun a => (name a.1.1,rankKey T a))

def solution (R : List Arm) (L : List Leaf) := solveRows (rows R L) L

namespace Layout
variable (D : Layout F)

def answer := solution D.bs D.es
def signs := D.restrict (Hub.sign D.answer.1)
def weight (a : B) := rankKey D.answer.1 (D.row a)

theorem good (p : ∃ s, F.Admits s) : F.Good D.signs := by
  obtain ⟨s,k⟩ := p
  exact valid (D:=D) (solve_correct ⟨_,D.feasible k.good⟩)

theorem weights (a : B) (k : Key) :
    (name (D.arm a),k) ∈ D.answer.2 ↔ D.weight a = k := by
  change (_,_) ∈ (rows D.bs D.es).map (fun r => (name r.1.1,rankKey D.answer.1 r)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨r,m,h⟩
    obtain ⟨b,rfl⟩ := (D.rows_iff ..).mp m
    have e := D.distinct b a (congrArg (@Prod.fst Nat Key) h)
    subst b; exact congrArg (@Prod.snd Nat Key) h
  rintro rfl
  exact ⟨_,(D.rows_iff _).mpr ⟨a,rfl⟩,rfl⟩

theorem weight_key (p : F.ret a e) :
    ∃ l t, Extrema F.height (F.ret a) l t ∧ D.weight a = key F.height D.signs l t := by
  obtain ⟨l,t,m,r,w,q⟩ := D.extrema p
  refine ⟨l,t,m,?_⟩
  change (Hub.sign D.answer.1 (focus _),hi (D.localSpan a),lo (D.localSpan a)) = _
  rw [q,w,r]; rfl

theorem ordered (p : ∃ s, F.Admits s) (r : F.rivals a b) (k : Le (D.weight a) (D.weight b))
    (u : F.ret a e) (v : F.ret b f) : Comes F.height D.signs e f := by
  obtain ⟨l,t,m,r₁⟩ := D.weight_key u
  obtain ⟨i,j,w,r₂⟩ := D.weight_key v
  rw [r₁,r₂] at k
  exact (D.good p).ordered r m w k u v

end Layout
end

end Reach.LR
