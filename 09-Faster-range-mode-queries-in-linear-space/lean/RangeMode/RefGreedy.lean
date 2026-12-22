module

public import RangeMode.LadderResult

@[expose] public section

namespace RangeMode.Ref
open Probe Packed Thin Digits Deep Fringe Ladder

/-- A common set of columns. Each pair of a row and a coordinate
is assigned to the first chosen column incident to it. -/
structure Graph where
  G : Nat
  d : Nat
  pos : 0 < G
  edge : Nat → Nat → Nat → Bool

namespace Graph

abbrev State := Nat → Mask

def hits (p : Graph) (r : State) (h : Nat) :=
  total p.G (fun g => total p.d (fun k => bit (r g k && p.edge g h k)))

def choose (p : Graph) (r : State) := Directory.champion (p.hits r) p.G
def free (p : Graph) : Nat → State
  | 0 => fun _ _ => true
  | s+1 =>
    let f := p.free s
    fun g k => f g k && !(p.edge g (p.choose f) k)

def ref (p : Graph) (s : Nat) := p.choose (p.free s)
def count (p : Graph) (s : Nat) := total p.G (fun g => weight p.d (p.free s g))

theorem ref_ok (p : Graph) (s : Nat) : p.ref s < p.G ∧
    ∀ h < p.G, p.hits (p.free s) h ≤ p.hits (p.free s) (p.ref s) :=
  Directory.champion_spec p.pos _

theorem free_next (p : Graph) (s g k : Nat) :
    p.free (s+1) g k = (p.free s g k && !p.edge g (p.ref s) k) := rfl

theorem free_iff (p : Graph) (s g k : Nat) :
    p.free s g k = true ↔ ∀ i < s, p.edge g (p.ref i) k = false := by
  induction s with
  | zero => simp [free]
  | succ s ih =>
    rw [free_next,Bool.and_eq_true,show ∀ b : Bool, (!b) = true ↔ b = false from by decide,ih]
    constructor
    · rintro ⟨h,hx⟩ i hi
      by_cases he : i = s
      · rwa [he]
      · exact h i (by omega)
    · intro h
      exact ⟨fun _ hi => h _ (by omega),h _ (by omega)⟩

theorem hits_mono (p : Graph) (s h : Nat) :
    p.hits (p.free (s+1)) h ≤ p.hits (p.free s) h := by
  apply total_le; intro g _
  apply count_le; intro k _
  simp only [free_next,Bool.and_eq_true]; grind

theorem gains (p : Graph) (s : Nat) :
    p.count (s+1)+p.hits (p.free s) (p.ref s) = p.count s := by
  rw [count,hits,count,← total_add]
  apply total_congr; intro g _
  rw [weight,weight,← total_add]
  apply total_congr; intro k _
  rw [free_next]
  cases p.free s g k <;> cases p.edge g (p.ref s) k <;> rfl

theorem sparse (p : Graph) (s h : Nat) (hh : h < p.G) :
    p.count s + s*p.hits (p.free s) h ≤ p.G*p.d := by
  induction s with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,count]
    exact total_bound fun g _ => Subset.weight_bound _ _
  | succ s ih =>
    have ha := Nat.mul_le_mul_left s (p.hits_mono s h)
    have hb := Nat.le_trans (p.hits_mono s h) ((p.ref_ok s).2 h hh)
    have := p.gains s
    rw [Nat.succ_mul]; omega

def load (p : Graph) (s g h : Nat) :=
  weight p.d (fun k => p.free s g k && p.edge g h k)

def flag (p : Graph) (s B g h : Nat) := decide (B < p.load s g h)

def failures (p : Graph) (s B : Nat) :=
  total p.G (fun g => weight p.G (p.flag s B g))

theorem exceptions (p : Graph) (s B : Nat) :
    s*(B*p.failures s B) ≤ p.G*(p.G*p.d) := by
  unfold failures weight
  rw [total_flip,← total_scale,← total_scale]
  apply total_bound; intro h hh
  apply Nat.le_trans _ (Nat.le_of_add_left_le (p.sparse s h hh))
  apply Nat.mul_le_mul_left
  unfold hits
  rw [← total_scale]
  apply total_le; intro g _
  change B*bit (p.flag s B g h) ≤ p.load s g h
  unfold bit flag
  split
  · rename_i he; rw [Nat.mul_one]; exact Nat.le_of_lt (of_decide_eq_true he)
  · rw [Nat.mul_zero]; omega

end Graph

end RangeMode.Ref
