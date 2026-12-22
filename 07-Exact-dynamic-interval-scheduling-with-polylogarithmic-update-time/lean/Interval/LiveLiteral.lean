module

public import Interval.LiveLocalWord

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

/-- The raw side of a stored point fits a two-bit position. -/
def Side : Point τ → Prop
  | .bot => True
  | .atKey _ a => a ≤ 2

def Center : Point τ → Prop
  | .bot => False
  | .atKey _ a => a = 1

variable {x y z : Point τ} {i j d n : Nat} {m : Tag τ} {v u : Value τ}

theorem Center.side (a : Center x) : Side x := by
  cases x <;> simp only [Center,Side] at * <;> omega

theorem Center.next (a : Center x) : Side x.next := by
  cases x <;> simp only [Center,Side,Point.next] at * <;> omega

theorem Side.prev (a : Side x) : Side x.prev := by
  cases x
  · trivial
  · unfold Side at a
    simp only [Point.prev,Side]; omega

theorem Side.later (a : Side x) (b : Side y) : Side (Live.later x y) := by
  unfold Live.later; split <;> assumption

theorem Center.cross (a : Center x) (v : Value τ) : Side (Tick.crossPoint v x) := by
  unfold Tick.crossPoint; split
  · exact a.side
  · exact a.next

structure Stored (d : Nat) (v : Value τ) : Prop where
  count : v.count ≤ d
  pos : 0 < v.count
  last : Center v.last

def Mark (d : Nat) : Tag τ → Prop
  | none => True
  | some v => Stored d v

theorem Mark.mono (h : Mark i m) (b : i ≤ j) : Mark j m := by
  cases m with
  | none => trivial
  | some v =>
    change Stored i v at h
    exact ⟨Nat.le_trans h.count b,h.pos,h.last⟩

theorem Mark.pick {a b : Tag τ} (x : Mark d a) (y : Mark d b) :
    Mark d (Rope.pick a b) := by cases a <;> assumption

structure Response (d : Nat) (x : Point τ) (v : Value τ) : Prop where
  count : v.count ≤ d
  zero : v.count = 0 → v.last = x
  last : 0 < v.count → Center v.last

theorem Response.use (a : Response d x v) (pos : 0 < v.count) :
    Stored d v := ⟨a.count,pos,a.last pos⟩

theorem Response.center (a : Response d x v) (c : Center x) : Center v.last := by
  by_cases k : v.count = 0
  · rw [a.zero k]; exact c
  · exact a.last (by omega)

theorem Response.side (a : Response d x v) (c : Side x) : Side v.last := by
  by_cases k : v.count = 0
  · rw [a.zero k]; exact c
  · exact (a.last (by omega)).side

theorem Response.add (a : Response i x u) (b : Response j u.last v) :
    Response (i+j) x (v.add u.count) := by
  refine ⟨Nat.add_le_add a.count b.count,?_,?_⟩
  · simp only [Value.add]
    intro eq; rw [b.zero (by omega),a.zero (by omega)]
  · simp only [Value.add]
    intro pos
    by_cases k : v.count = 0
    · rw [b.zero k]
      exact a.last (by omega)
    exact b.last (by omega)

theorem Stored.reply (h : Stored d v) (x : Point τ) : Response d x v :=
  ⟨h.count,fun z => (Nat.ne_of_gt h.pos z).elim,fun _ => h.last⟩

/-- Counts and endpoint fields throughout an AVL page, including
the cached sample and last edge. Heights are bounded by addresses. -/
inductive Page : Nat → Rope τ → Prop where
  | run {d : Nat} {v : _} : Mark d v → Page d (.run v)
  | node {d h : Nat} {e s : _} {k : _} {l r : _} : Mark d e → Mark d s → Side k → Page d l → Page d r →
      Page d (.node h e s k l r)

variable {l r t : Rope τ} {k : Point τ}

theorem Page.edge (a : Page d t) : Mark d t.edge := by
  cases a with
  | run h => exact h
  | node e _ _ _ _ => exact e

theorem Page.sample (a : Page d t) : Mark d t.sample := by
  cases a with
  | run h => exact h
  | node _ s _ _ _ => exact s

theorem Page.mono (a : Page i t) (m : i ≤ j) : Page j t := by
  induction a with
  | run v => exact .run (v.mono m)
  | node e s k _ _ il ir => exact .node (e.mono m) (s.mono m) k il ir

theorem Page.fork (a : Page d l) (b : Page d r) (x : Side k) : Page d (Rope.fork k l r) :=
  .node b.edge (a.sample.pick b.sample) x a b

end Width
end Interval.Live
