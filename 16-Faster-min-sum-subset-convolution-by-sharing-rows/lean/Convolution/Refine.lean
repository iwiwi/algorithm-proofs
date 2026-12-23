module

public import Convolution.Equality.All

@[expose] public section
set_option autoImplicit false

/-! Simultaneous leading-bit refinement for signed inputs. We ask only
about the two smallest possible next values. A witness for the previous
minimum gives an upper bound, even if some old nonminimum ties it. -/

namespace MSSC

def highBits (b i : Nat) (v : Int) := (v + (2:Int)^b) / (2:Int)^(b+1-i)
def prefixTable (n b i : Nat) (f : Table) :=
  support (cube n) (fun s => highBits b i (f s))

theorem shifted_range {b : Nat} {v : Int} (h : v.natAbs < 2^b) :
    0 ≤ v + (2:Int)^b ∧ v + (2:Int)^b < (2:Int)^(b+1) := by
  have h' : ((2^b:Nat):Int) = (2:Int)^b := Int.natCast_pow 2 b
  rw [Int.pow_succ]
  omega

theorem high_zero {b : Nat} {v : Int} (h : v.natAbs < 2^b) : highBits b 0 v = 0 :=
  Int.ediv_eq_zero_of_lt (shifted_range h).1 (shifted_range h).2

theorem high_final (b : Nat) (v : Int) : highBits b (b+1) v = v + (2:Int)^b := by
  simp [highBits]

theorem high_step {i b : Nat} (h : i < b+1) (v : Int) :
    2*highBits b i v ≤ highBits b (i+1) v ∧ highBits b (i+1) v ≤ 2*highBits b i v + 1 := by
  have e : highBits b (i+1) v / 2 = highBits b i v := by
    unfold highBits
    rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (Int.pow_pos (by decide))),← Int.pow_succ,
      show (b + 1 - (i+1)).succ = b+1-i by omega]
  omega

theorem prefix_bound {n b : Nat} {f : Table} (hf : ∀ a, (f a).natAbs < 2^b)
    (i : Nat) (a : Mask) : (prefixTable n b i f a).natAbs ≤ 2^(b+1) := by
  unfold prefixTable support
  split
  · unfold highBits
    apply Nat.le_trans (Int.natAbs_ediv_le_natAbs _ _)
    have := shifted_range (hf a)
    have e : ((2^(b+1):Nat):Int) = (2:Int)^(b+1) := Int.natCast_pow 2 _
    omega
  · exact Nat.zero_le _

theorem table_step {n i b : Nat} (h : i < b+1) (f : Table) (s : Mask) :
    2*prefixTable n b i f s ≤ prefixTable n b (i+1) f s ∧
      prefixTable n b (i+1) f s ≤ 2*prefixTable n b i f s + 1 := by
  unfold prefixTable support
  split
  · exact high_step h _
  · simp

def threshold (n : Nat) (h : Table) (c : Int) :=
  support (cube n) (fun s => 2 * h s + c)

def selectValue (v c₀ c₁ : Int) :=
  if c₀ = 0 then (if c₁ = 0 then 2*v+2 else 2*v+1) else 2*v

namespace Input

def leftAt (x : Input) (i : Nat) := prefixTable x.n x.b i x.f
def rightAt (x : Input) (i : Nat) := prefixTable x.n x.b i x.g
def sumAt (x : Input) (i : Nat) (a b : Mask) := x.leftAt i a + x.rightAt i b

def query (x : Input) (i : Nat) (h : Table) (c : Int) : Query :=
  ⟨x.n,x.b+4,x.leftAt (i+1),x.rightAt (i+1),threshold x.n h c⟩

def step (x : Input) (i : Nat) (h : Table) :=
  support (cube x.n) (fun s =>
    selectValue (h s) ((x.query i h 0).result s) ((x.query i h 1).result s))

def state (x : Input) : Nat → Table
  | 0 => fun _ => 0
  | i+1 => x.step i (x.state i)

def solve (x : Input) :=
  support (cube x.n) (fun s => x.state (x.b+1) s - 2 * (2:Int)^x.b)

def Invariant (x : Input) (i : Nat) (h : Table) :=
  (∀ s, s ∉ cube x.n → h s = 0) ∧
  ∀ s ∈ cube x.n, (∃ a b, Cut a b s ∧ h s = x.sumAt i a b) ∧
    ∀ a b, Cut a b s → h s ≤ x.sumAt i a b

variable {x : Input} {i : Nat} {h : Table} {s : Mask}

theorem sum_zero (x : Input) (a b : Mask) : x.sumAt 0 a b = 0 := by
  simp [sumAt,leftAt,rightAt,prefixTable,support,high_zero (x.smallF a),high_zero (x.smallG b)]

theorem zero_cut (s : Mask) : Cut s (zeros s.length) s := by
  induction s with
  | nil => exact .nil
  | cons a s ih =>
    rw [List.length_cons,zeros_succ]
    cases a
    · exact .outside ih
    · exact .left ih

theorem sum_step (lt : i < x.b+1) (a b : Mask) :
    2*x.sumAt i a b ≤ x.sumAt (i+1) a b ∧ x.sumAt (i+1) a b ≤ 2*x.sumAt i a b + 2 := by
  have := table_step (n := x.n) lt x.f a
  have := table_step (n := x.n) lt x.g b
  unfold sumAt leftAt rightAt
  omega

theorem query_hit (i : Nat) (h : Table) (hs : s ∈ cube x.n) (c : Int) :
    (x.query i h c).result s ≠ 0 ↔ ∃ a b, Cut a b s ∧ x.sumAt (i+1) a b = 2*h s + c := by
  have e : s ∈ cube (x.query i h c).n := hs
  rw [Query.result_nonzero e]
  simp only [query,sumAt,threshold,support_on _ hs]

theorem advance (lt : i < x.b+1) (old : x.Invariant i h) : x.Invariant (i+1) (x.step i h) := by
  refine ⟨fun _ hs => support_off _ hs,?_⟩
  intro s hs
  obtain ⟨⟨a,b,hc,he⟩,hl⟩ := old.2 s hs
  have lower (u v : Mask) (h' : Cut u v s) : 2*h s ≤ x.sumAt (i+1) u v := by
    have := hl u v h'
    have := (sum_step lt u v).1
    omega
  have upper : x.sumAt (i+1) a b ≤ 2*h s + 2 := by
    rw [he]; exact (sum_step lt a b).2
  rw [step,support_on _ hs,selectValue]
  split
  · rename_i miss
    have strict (u v : Mask) (h' : Cut u v s) : 2*h s + 1 ≤ x.sumAt (i+1) u v := by
      have hn : x.sumAt (i+1) u v ≠ 2*h s + 0 := fun e =>
        (query_hit i h hs 0).mpr ⟨u,v,h',e⟩ miss
      have := lower u v h'
      omega
    split
    · rename_i miss'
      have last (u v : Mask) (h' : Cut u v s) : 2*h s + 2 ≤ x.sumAt (i+1) u v := by
        have hn : x.sumAt (i+1) u v ≠ 2*h s + 1 := fun e =>
          (query_hit i h hs 1).mpr ⟨u,v,h',e⟩ miss'
        have := strict u v h'
        omega
      exact ⟨⟨a,b,hc,Int.le_antisymm (last a b hc) upper⟩,last⟩
    · rename_i hit
      obtain ⟨u,v,h',e⟩ := (query_hit i h hs 1).mp hit
      exact ⟨⟨u,v,h',e.symm⟩,strict⟩
  · rename_i hit
    obtain ⟨u,v,h',e⟩ := (query_hit i h hs 0).mp hit
    exact ⟨⟨u,v,h',by omega⟩,lower⟩

theorem state_correct (x : Input) (i : Nat) (hi : i ≤ x.b+1) : x.Invariant i (x.state i) := by
  induction i with
  | zero =>
    refine ⟨fun _ _ => rfl,fun s _ => ⟨⟨_,_,zero_cut s,(x.sum_zero ..).symm⟩,?_⟩⟩
    intro a b _; simp [state,sum_zero]
  | succ i ih => exact advance hi (ih (by omega))

theorem state_bound (x : Input) (i : Nat) (hi : i ≤ x.b+1) (s : Mask) :
    (x.state i s).natAbs ≤ 2^(x.b+2) := by
  have h := state_correct x i hi
  by_cases hs : s ∈ cube x.n
  · obtain ⟨a,b,_,he⟩ := (h.2 s hs).1
    have hl := prefix_bound (n := x.n) x.smallF i a
    have hr := prefix_bound (n := x.n) x.smallG i b
    rw [he,sumAt,leftAt,rightAt,show x.b+2 = x.b+1+1 by rfl,Nat.pow_succ _ (x.b+1)]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
  · rw [h.1 _ hs]; exact Nat.zero_le _

theorem query_bound (x : Input) (i : Nat) (hi : i < x.b+1) (c : Int) (hc : c = 0 ∨ c = 1) :
    (x.query i (x.state i) c).bounded := by
  intro a
  have hl := prefix_bound (n := x.n) x.smallF (i+1) a
  have hr := prefix_bound (n := x.n) x.smallG (i+1) a
  have hh := x.state_bound i (by omega) a
  have hp : 0 < 2^x.b := Nat.pow_pos (by decide)
  simp only [query,leftAt,rightAt,threshold,support]
  rw [Nat.pow_add] at hl hr hh ⊢
  split <;> omega

theorem sum_final (x : Input) {a b s : Mask} (hs : s ∈ cube x.n) (h : Cut a b s) :
    x.sumAt (x.b+1) a b = x.f a + x.g b + 2*(2:Int)^x.b := by
  have ha := mem_cube.mpr (h.len.1.trans (mem_cube.mp hs))
  have hb := mem_cube.mpr (h.len.2.trans (mem_cube.mp hs))
  rw [sumAt,leftAt,rightAt,prefixTable,prefixTable,support_on _ ha,support_on _ hb,high_final,high_final]
  omega

theorem correct (x : Input) : Exact x x.solve := by
  refine ⟨fun s hs => support_off _ (fun h => hs (mem_cube.mp h)),?_⟩
  intro s hs
  have hm := mem_cube.mpr hs
  obtain ⟨⟨a,b,hc,he⟩,hl⟩ := (state_correct x (x.b+1) (Nat.le_refl _)).2 s hm
  rw [solve,support_on _ hm]
  rw [x.sum_final hm hc] at he
  refine ⟨⟨a,b,hc,by omega⟩,?_⟩
  intro u v h
  have e := hl u v h
  rw [x.sum_final hm h] at e
  omega

end Input
end MSSC
