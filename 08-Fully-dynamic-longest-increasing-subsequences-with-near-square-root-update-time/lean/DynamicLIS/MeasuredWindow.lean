module

public import DynamicLIS.MachineSearch

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

variable {cut : Code}

def window (mix cut : Code) :=
  let split := splitAt mix cut
  Code.thenDo (.pair (.thenDo (.pair lo hi.getR) split) hi.getL)
    (.pair (.thenDo (.pair lo.getL hi) split) lo.getR)

def windowCost (W u v : Nat) := 2*splitCost W u v+40

def segment (xs : List T) (i j : Nat) := (xs.take j).drop i

theorem Mixer.window (m : Mixer M W mix u) (s : Cutter M W cut v) (hx : Stores M xs p)
    (hv : M.valid xs) (hw : 3*xs.length≤W) (hij : i≤j) :
    ∃ l z r,Runs W self (Measured.window mix cut) (interval p i j)
      (.pair (.pair l z) r) (windowCost W u v) ∧
      Stores M (xs.take i) l ∧ Stores M (segment xs i j) z ∧ Stores M (xs.drop j) r := by
  obtain ⟨q,r,he,hq,hr⟩ := m.split (self := self) (i := j) s hx hv hw
  obtain ⟨l,z,hf,hl,hz⟩ := m.split (self := self) (i := i) s hq (Schema.take hv j)
    (by simp only [List.length_take]; omega)
  rw [List.take_take,Nat.min_eq_left hij] at hl
  have h : Runs W self hi (interval p i j) (.pair (.nat i) (.nat j)) 1 := .right
  have x := ((Runs.left.pair h.getR).seq he).pair h.getL
  have h' : Runs W self lo (.pair (.pair q r) (.nat i)) _ 1 := .left
  have y := ((h'.getL.pair Runs.right).seq hf).pair h'.getR
  exact ⟨l,z,r,(x.seq y).weaken (by unfold windowCost; omega),hl,hz,hr⟩

def slice (mix cut : Code) := (window mix cut).getL.getR

theorem Mixer.slice (m : Mixer M W mix u) (s : Cutter M W cut v) (hx : Stores M xs p)
    (hv : M.valid xs) (hw : 3*xs.length≤W) (hij : i≤j) :
    ∃ z,Runs W self (Measured.slice mix cut) (interval p i j)
      z (windowCost W u v+6) ∧ Stores M (segment xs i j) z := by
  obtain ⟨_,_,_,h,_,hz,_⟩ := m.window (self := self) s hx hv hw hij
  exact ⟨_,h.getL.getR,hz⟩

def edited (xs : List T) (i j : Nat) (ys : List T) :=
  xs.take i ++ ys ++ xs.drop j

def splice (mix cut : Code) :=
  Code.thenDo (.pair (.thenDo lo (window mix cut)) hi)
    (.thenDo (.pair (.thenDo (.pair lo.getL.getL hi) (join mix)) lo.getR) (join mix))

def spliceCost (W u v : Nat) := windowCost W u v + 2*joinCost W u + 50

theorem Mixer.splice (m : Mixer M W mix u) (s : Cutter M W cut v) (hx : Stores M xs p)
    (hy : Stores M ys q) (hv : M.valid xs) (hw : 3*xs.length≤W) (hij : i≤j)
    (hv' : M.valid (edited xs i j ys)) (hw' : 3*(edited xs i j ys).length≤W) :
    ∃ z,Runs W self (Measured.splice mix cut) (.pair (interval p i j) q)
      z (spliceCost W u v) ∧ Stores M (edited xs i j ys) z := by
  obtain ⟨l,z,r,h,hl,_,hr⟩ := m.window (self := self) s hx hv hw hij
  unfold edited at hv' hw'
  obtain ⟨b,y,hb,hn⟩ := m.concat (self := self) hl hy (M.pre hv')
    (by rw [List.length_append] at hw'; omega)
  obtain ⟨a,w,ha,hm⟩ := m.concat (self := self) ⟨b,hn⟩ hr hv' hw'
  have h₁ : Runs W self lo (.pair (interval p i j) q) _ 1 := .left
  have h₂ : Runs W self lo (.pair (.pair (.pair l z) r) q) _ 1 := .left
  have f := (h₁.seq h).pair Runs.right
  have g := (((h₂.getL.getL.pair Runs.right).seq hb).pair h₂.getR).seq ha
  exact ⟨_,(f.seq g).weaken (by unfold spliceCost; omega),a,hm⟩

omit [LT K] [DecidableLT K] in
theorem segment_one (hi : i<xs.length) : segment xs i (i+1)=[xs[i]] := by
  unfold segment
  rw [List.take_add_one,List.getElem?_eq_getElem hi,List.drop_append_of_le_length
    (by simp; omega),List.drop_eq_nil_of_le (by simp; omega)]
  rfl

omit [LT K] [DecidableLT K] in
theorem edited_one {y : T} (hi : i<xs.length) : edited xs i (i+1) [y]=xs.set i y := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [edited] at ih ⊢; exact ih (Nat.lt_of_succ_lt_succ hi)

end DynamicLIS.Measured
