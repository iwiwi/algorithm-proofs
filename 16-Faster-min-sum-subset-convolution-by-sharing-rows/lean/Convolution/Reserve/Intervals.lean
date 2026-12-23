module

public import Convolution.Reserve.Signals

@[expose] public section
set_option autoImplicit false

/-!
A pass may see no cuts at a given output. Its provisional answer stays
above some feasible sum, and below every served sum. On an empty output
the only needed assertion is the first one. Taking a minimum across passes
therefore suffices, without storing a separate sentinel or validity bit.
-/

namespace MSSC.Reserve

def step (x : Input) (j i : Nat) (h : Table) := support (cube x.n) fun s =>
  selectValue (h s) (flags (x.query i h 0) j s) (flags (x.query i h 1) j s)

def state (x : Input) (j : Nat) : Nat → Table
  | 0 => fun _ => 0
  | i+1 => step x j i (state x j i)

def value (x : Input) (j : Nat) :=
  support (cube x.n) fun s => state x j (x.b+1) s - 2 * (2:Int)^x.b

def interval (x : Input) (j i : Nat) (s : Mask) (v : Int) : Prop :=
  (∃ a b, Cut a b s ∧ x.sumAt i a b ≤ v) ∧
    ∀ a b, Cut a b s → Serves x.n j a b s → v ≤ x.sumAt i a b

variable {x : Input} {s a b : Mask} {i j : Nat} {h : Table} {c : Int}

theorem heard (hs : s ∈ cube x.n) (g : flags (x.query i h c) j s ≠ 0) :
    ∃ a b, Cut a b s ∧ x.sumAt (i+1) a b = 2*h s + c := by
  simpa only [Input.query,Input.sumAt,threshold,support_on _ hs] using flags_sound g

theorem audible (hs : s ∈ cube x.n) (ha : Serves x.n j a b s)
    (e : x.sumAt (i+1) a b = 2*h s + c) : flags (x.query i h c) j s ≠ 0 := by
  apply ha _ rfl
  simpa only [Input.query,Input.sumAt,threshold,support_on _ hs] using e

theorem invariant (j : Nat) (hs : s ∈ cube x.n) (hi : i ≤ x.b+1) :
    interval x j i s (state x j i s) := by
  induction i with
  | zero =>
    refine ⟨⟨_,_,Input.zero_cut s,by simp [Input.sum_zero,state]⟩,?_⟩
    intro a b _ _;simp [Input.sum_zero,state]
  | succ i ih =>
    obtain ⟨⟨a,b,hc,he⟩,hl⟩ := ih (by omega)
    have g := (Input.sum_step (x := x) hi a b).2
    rw [state,step,support_on _ hs,selectValue]
    constructor
    · split
      · split
        · exact ⟨a,b,hc,by omega⟩
        · rename_i hit
          obtain ⟨u,v,h,e⟩ := heard hs hit
          exact ⟨u,v,h,Int.le_of_eq e⟩
      · rename_i hit
        obtain ⟨u,v,h,e⟩ := heard hs hit
        exact ⟨u,v,h,by omega⟩
    · intro u v h h'
      have := hl u v h h'
      have := (Input.sum_step (x := x) hi u v).1
      split
      · rename_i miss
        have no : x.sumAt (i+1) u v ≠ 2*state x j i s + 0 :=
          fun e => audible hs h' e miss
        split
        · rename_i miss'
          have no' : x.sumAt (i+1) u v ≠ 2*state x j i s + 1 :=
            fun e => audible hs h' e miss'
          omega
        · omega
      · omega

theorem state_bounds (x : Input) (j i : Nat) (s : Mask) :
    0 ≤ state x j i s ∧ state x j i s + 2 ≤ 2*(2:Int)^i := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    rw [state,step,Int.pow_succ]
    unfold support selectValue
    split
    · dsimp only
      split
      · split <;> omega
      · omega
    · omega

theorem state_small (x : Input) (j i : Nat) (hi : i ≤ x.b+1) (s : Mask) :
    (state x j i s).natAbs ≤ 2^(x.b+2) := by
  have h := state_bounds x j i s
  have u : ((2^i:Nat):Int)=(2:Int)^i := Int.natCast_pow 2 _
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [Nat.pow_succ _ (x.b+1)]
  omega

theorem query_bound (x : Input) (j i : Nat) (hi : i < x.b+1) (c : Int) (hc : c = 0 ∨ c = 1) :
    (x.query i (state x j i) c).bounded := by
  intro a
  have hl := MSSC.prefix_bound (n := x.n) x.smallF (i+1) a
  have hr := MSSC.prefix_bound (n := x.n) x.smallG (i+1) a
  have hh := state_small x j i (by omega) a
  have hp : 0 < 2^x.b := Nat.pow_pos (by decide)
  simp only [Input.query,Input.leftAt,Input.rightAt,threshold,support]
  rw [Nat.pow_add] at hl hr hh ⊢
  split <;> omega

theorem lower (hs : s.length=x.n) (j : Nat) : x.solve s ≤ value x j s := by
  have hm := mem_cube.mpr hs
  obtain ⟨a,b,hc,he⟩ := (invariant j hm (Nat.le_refl _)).1
  have := (x.correct.2 s hs).2 _ _ hc
  rw [x.sum_final hm hc] at he
  rw [value,support_on _ hm]
  omega

theorem equal (hs : s.length=x.n) : ∃ j < passes x.n, value x j s = x.solve s := by
  obtain ⟨a,b,hc,he⟩ := (x.correct.2 s hs).1
  obtain ⟨j,hj,h⟩ := covers hs hc
  have hm := mem_cube.mpr hs
  have g := (invariant j hm (Nat.le_refl _)).2 a b hc h
  rw [x.sum_final hm hc] at g
  refine ⟨j,hj,Int.le_antisymm ?_ (lower hs _)⟩
  rw [value,support_on _ hm]
  omega

theorem small (hs : s.length=x.n) (j : Nat) : (value x j s).natAbs < 2^(x.b+1) := by
  obtain ⟨a,b,hc,he⟩ := (x.correct.2 s hs).1
  have lo := lower hs j
  rw [he] at lo
  have high := (state_bounds x j (x.b+1) s).2
  rw [Int.pow_succ] at high
  rw [value,support_on _ (mem_cube.mpr hs)] at lo ⊢
  have := x.smallF a
  have := x.smallG b
  have e : ((2^x.b:Nat):Int)=(2:Int)^x.b := Int.natCast_pow 2 _
  rw [Nat.pow_succ]
  omega

end MSSC.Reserve
