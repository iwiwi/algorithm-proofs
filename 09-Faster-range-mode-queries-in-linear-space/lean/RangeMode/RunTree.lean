module

public import RangeMode.RunNested

@[expose] public section

/-! Binary refinements alternate the two axes. Lists in visit specify
the left-to-right output stream, with no copying of earlier outputs. -/
namespace RangeMode.Run

inductive Tree (α : Type) where
  | leaf : Interval → α → Tree α
  | fork : Interval → Tree α → Tree α → Tree α

namespace Tree

variable {α : Type}

def root : Tree α → Interval
  | leaf g _ => g
  | fork g _ _ => g

def all : Tree α → List Interval
  | leaf g _ => [g]
  | fork g l r => g :: (l.all ++ r.all)

def nested : Tree α → Prop
  | leaf _ _ => True
  | fork g l r => l.nested ∧ r.nested ∧ l.root.sub g ∧ r.root.sub g

def need (m : Nat) : Tree α → List α
  | leaf g v => if g.weight m = 0 then [] else [v]
  | fork _ l r => need m l ++ need m r

theorem stop {t : Tree α} (h : t.nested) {m : Nat} (hm : 0 < m)
    (hs : t.root.weight m = 0) : t.need m = [] := by
  induction t with
  | leaf g v => simp [need,show g.weight m = 0 from hs]
  | fork g l r ih il =>
    obtain ⟨hl,hr,h1,h2⟩ := h
    rw [need,ih hl (Interval.inherits hm h1 hs),il hr (Interval.inherits hm h2 hs)]
    rfl

structure Trace (α : Type) where
  out : List α
  time : Nat

def visit (m : Nat) : Tree α → Trace α
  | leaf g v =>
    let f := g.weight m
    if f = 0 then ⟨[],128⟩ else ⟨[v],128+128*f⟩
  | fork g l r =>
    if g.weight m = 0 then ⟨[],128⟩ else
    let a := visit m l
    let b := visit m r
    ⟨a.out ++ b.out,128+a.time+b.time⟩

theorem visit_eq {t : Tree α} (h : t.nested) {m : Nat} (hm : 0 < m) :
    (t.visit m).out = t.need m := by
  induction t with
  | leaf g v => simp only [visit,need]; split <;> rfl
  | fork g l r ih il =>
    rw [visit]; split
    · rename_i hs
      exact (stop h hm hs).symm
    · rw [need]
      simp only [ih h.1,il h.2.1]

theorem visit_time (t : Tree α) {m : Nat} (hm : 0 < m) :
    (t.visit m).time ≤ 128 + 256*hits m (gaps t.all) := by
  induction t with
  | leaf g v =>
    have he := g.weight_eq hm
    simp only [visit,all,gaps,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    split <;> dsimp only <;> omega
  | fork g l r ih il =>
    have he := g.weight_eq hm
    have ha : gaps (fork g l r).all = g.ds ++ (gaps l.all ++ gaps r.all) := by
      simp [gaps,all]
    rw [ha,hits_append,hits_append,visit]
    split <;> dsimp only <;> omega

theorem visit_bound {t : Tree α} (ht : t.nested) {k K U h p r : Nat}
    (hk : 0 < k) (hh : 0 < h) (hp : 0 < p) (hl : p ≤ h^r) (hu : h^r ≤ 2^r*p)
    (hU : ∀ g ∈ t.all, -(U : Int) ≤ g.lo ∧ g.hi ≤ U)
    (hK : constant k ^ (2^k) * U ≤ K^k) :
    let m := iterate (potential t.all) h r
    (t.visit m).out = t.need m ∧
    p * (t.visit m).time ≤ 128*p + 256*(K^r*volume t.all) := by
  obtain ⟨hm,_,he⟩ := select_bound hk hh hl hu hU hK
  have h1 := Nat.lt_of_lt_of_le hp hm
  refine ⟨visit_eq ht h1,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (visit_time t h1))
  rw [Nat.mul_add,Nat.mul_comm p 128,Nat.mul_left_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

end Tree
end RangeMode.Run
