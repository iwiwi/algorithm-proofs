module

public import RangeMode.KLForms
public import RangeMode.Bounds

@[expose] public section

/-! Only product leaves consume space in the tree. The other leaves
call an oracle on a base-M path. This oracle is instantiated by two
packet indexes in the next file. -/
namespace RangeMode.Bulk
open Rule Digits Thin

abbrev Factors := Nat → Nat → Nat → Work Int

def FactorSpec (m r c z t code radix : Nat) (X Y : Matrix) (f : Factors) : Prop :=
  ∀ path i j, i < r → j < c →
    (f (code + radix * path) i j).val =
      entry z ((left m).chain t path X) ((right m).chain t path Y) i j

theorem step_chain (T : Tile) {u : Nat} (hu : u < T.M) (t v : Nat) (X : Matrix) :
    T.chain (t+1) (u + T.M*v) X = T.chain t v (T.step u X) := by
  rw [Tile.chain,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ T.hm,
    Nat.div_eq_of_lt hu,Nat.zero_add]

theorem factor_next {m r c z t code radix u : Nat} {X Y : Matrix} {f : Factors}
    (h : FactorSpec m r c z (t+1) code radix X Y f) (hu : u < count m) :
    FactorSpec m r c z t (code + radix*u) (radix * count m)
      ((left m).step u X) ((right m).step u Y) f := by
  intro v i j hi hj
  have e := h (u+count m*v) i j hi hj
  rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,e]
  rw [show count m = (left m).M from rfl,step_chain _ hu]
  rw [show (left m).M = (right m).M from rfl,step_chain _ hu]

theorem factor_private {m r c z t code radix u : Nat} {X Y : Matrix} {f : Factors}
    (h : FactorSpec m r c z (t+1) code radix X Y f) (hu : u < privateCount m) :
    FactorSpec m r c z t (code + radix*u) (radix * count m) (PL m X u) (PR m Y u) f := by
  have e := factor_next h (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ (common m)))
  rw [left_private hu,right_private hu] at e
  exact e

theorem factor_shared {m r c z t code radix u : Nat} {X Y : Matrix} {f : Factors}
    (h : FactorSpec m r c z (t+1) code radix X Y f) (hu : u < common m) :
    FactorSpec m r c z t (code + radix*(privateCount m+u)) (radix * count m)
      (SL m X u) (SR m Y u) f := by
  have e := factor_next h (Nat.add_lt_add_left hu (privateCount m))
  rw [left_shared,right_shared] at e
  exact e

def materialize (m r c z : Nat) : Nat → Nat → Matrix → Matrix → Mem
  | t, 0, X, Y => pack (cols m c t) (entry (2^t*z) X Y)
  | 0, _+1, _, _ => fun _ => 0
  | t+1, s+1, X, Y =>
    append (privateCount m * full m r c t (s+1))
      (pack (full m r c t (s+1)) (fun u =>
        materialize m r c z t (s+1) (PL m X u) (PR m Y u)))
      (pack (full m r c t s) (fun u =>
        materialize m r c z t s (SL m X u) (SR m Y u)))

def descend (m r c : Nat) (f : Factors) :
    Nat → Nat → Mem → Nat → Nat → Nat → Nat → Work Int
  | t, 0, mem, _, _, i, j => ⟨mem (pair (cols m c t) i j),10⟩
  | 0, _+1, _, code, _, i, j => f code i j
  | t+1, s+1, mem, code, radix, i, j =>
    let i' := i / rowSize m
    let j' := j / colSize m
    let wp := full m r c t (s+1)
    let ws := full m r c t s
    let tail := view mem (privateCount m * wp)
    let p := own m i j
    let dx := radix * count m
    Work.charge 128 (combine
      (descend m r c f t (s+1) (view mem (p * wp)) (code + radix*p) dx i' j')
      (fun a b =>
        let u := shared m i j a b
        descend m r c f t s (view tail (u * ws)) (code + radix*(privateCount m + u)) dx i' j'))

theorem descend_eq {m r c z t s code radix i j : Nat} {X Y : Matrix} {mem : Mem} {f : Factors}
    (h : FactorSpec m r c z t code radix X Y f)
    (hm : Agrees (full m r c t s) mem (materialize m r c z t s X Y))
    (hi : i < rows m r t) (hj : j < cols m c t) :
    (descend m r c f t s mem code radix i j).val = entry (2^t*z) X Y i j := by
  induction t generalizing X Y i j mem code radix s with
  | zero =>
    cases s with
    | zero =>
      rw [full,materialize] at hm
      have hp := hm _ (pair_lt hi hj)
      rw [pack,pair_fst hj,pair_snd hj] at hp
      exact hp
    | succ s =>
      rw [rows_zero] at hi
      rw [cols_zero] at hj
      simpa [Tile.chain,descend] using h 0 i j hi hj
  | succ t ih =>
    cases s with
    | zero =>
      rw [full,materialize] at hm
      have hp := hm _ (pair_lt hi hj)
      rw [pack,pair_fst hj,pair_snd hj] at hp
      exact hp
    | succ s =>
      rw [full,materialize] at hm
      rw [rows_step] at hi
      rw [cols_step] at hj
      have hi' := (Nat.div_lt_iff_lt_mul (row_pos m)).mpr hi
      have hj' := (Nat.div_lt_iff_lt_mul (col_pos m)).mpr hj
      have hp := ih (factor_private h (own_lt m i j))
        (pack_at (left_part hm) (own_lt m i j)) hi' hj'
      have hs := fun a ha b hb =>
        ih (factor_shared h (shared_lt m i j (a := a) (b := b) ha hb))
          (pack_at (right_part hm) (shared_lt m i j ha hb)) hi' hj'
      have he := decode m (2^t*z) X Y i j
      dsimp only at he
      rw [Nat.pow_succ',Nat.mul_assoc,← he]
      simp only [descend,Work.charge,combine,hp]
      apply congrArg (fun v => v - entry (2^t*z) (PL m X (own m i j))
        (PR m Y (own m i j)) (i/rowSize m) (j/colSize m))
      exact six_congr hs

theorem descend_time {f : Factors} {T : Nat} (hf : ∀ p i j, (f p i j).time ≤ T)
    (m r c t s : Nat) (mem : Mem) (code radix i j : Nat) :
    (descend m r c f t s mem code radix i j).time + 128 ≤ (T+140)*leaves t s := by
  induction t generalizing s mem code radix i j with
  | zero =>
    have := hf code i j
    cases s <;> simp only [descend,leaves,Nat.mul_one] <;> omega
  | succ t ih =>
    cases s with
    | zero => simp only [descend,leaves,Nat.mul_one]; omega
    | succ s =>
      let i' := i/rowSize m
      let j' := j/colSize m
      let p := own m i j
      let dx := radix * count m
      let wp := full m r c t (s+1)
      let ws := full m r c t s
      let tail := view mem (privateCount m*wp)
      have hp := ih (s+1) (view mem (p*wp)) (code+radix*p) dx i' j'
      have hs := fun a b =>
        let u := shared m i j a b
        ih s (view tail (u*ws)) (code+radix*(privateCount m+u)) dx i' j'
      have h00 := hs 0 0
      have h01 := hs 0 1
      have h02 := hs 0 2
      have h10 := hs 1 0
      have h11 := hs 1 1
      have h12 := hs 1 2
      dsimp only [wp,ws,p,tail,dx,i',j'] at hp h00 h01 h02 h10 h11 h12
      simp only [descend,Work.charge,combine,leaves]
      rw [Nat.mul_add (T+140),Nat.mul_left_comm (T+140) 6]
      omega

end RangeMode.Bulk
