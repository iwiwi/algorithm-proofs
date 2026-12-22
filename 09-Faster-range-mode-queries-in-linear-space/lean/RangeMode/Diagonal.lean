module

public import RangeMode.Traffic

@[expose] public section

/-! A fooling set argument for the block-interaction model. Every
diagonal pair (x, complement x) has Boolean dot product zero. If two
different pairs have matching short transcripts, some cross pair has
dot product one and the answer would need to witness that difference. -/

namespace RangeMode.Mix
open Probe

structure Job where
  q : Nat
  m : Nat
  pad : Nat

def other (m x : Nat) := x ^^^ (2^m-1)

theorem other_lt {m x : Nat} (hx : x < 2^m) : other m x < 2^m :=
  Nat.xor_lt_two_pow hx (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))

theorem other_other (m x : Nat) : other m (other m x) = x := by
  simp [other,Nat.xor_assoc]

theorem other_bit {m k : Nat} (h : k < m) (x : Nat) :
    (other m x).testBit k = !(x.testBit k) := by
  simp [other,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,h]

namespace Job

def instanceOf (J : Job) (D : Data) : BMM.Problem :=
  ⟨J.m,J.q,J.q,fun i => (D i).testBit, fun j => (D (J.q+j)).testBit,J.pad⟩

theorem length (J : Job) (D : Data) :
    (J.instanceOf D).array.length = (J.q+1+J.q)*J.m + J.pad :=
  BMM.Problem.array_length _

def diagonal (J : Job) (D : Data) (i j x : Nat) :=
  plant D i (J.q+j) x (other J.m x)

theorem left_data {J : Job} {i : Nat} (hi : i < J.q) (D : Data) (j x y : Nat) :
    (J.instanceOf (plant D i (J.q+j) x y)).X i = x.testBit := by
  simp [instanceOf,plant,edit,show i ≠ J.q+j by omega]

theorem right_data (J : Job) (D : Data) (i j x y : Nat) :
    (J.instanceOf (plant D i (J.q+j) x y)).Y j = y.testBit := by
  simp [instanceOf,plant,edit]

end Job

structure Algorithm (ps : Parts) (M : Nat) where
  mem : Store ps M
  plan : Nat → Nat → Component

namespace Algorithm
variable {ps : Parts} {M : Nat} (A : Algorithm ps M)

def task (J : Job) (i j : Nat) (D : Data) :=
  A.plan ((J.instanceOf D).start i) ((J.instanceOf D).stop j)

def out (J : Job) (t i j : Nat) (D : Data) :=
  ask (A.mem.read D) t (A.task J i j D)

def ExactOn (J : Job) (t : Nat) :=
  ∀ D i j, i < J.q → j < J.q →
  let P := J.instanceOf D
  Exact P.array (P.start i) (P.stop j) (A.out J t i j D)

/-- Record both boundary cardinalities in addition to the probe
transcript. A final bit disambiguates the witness on crossed inputs. -/
def key (J : Job) (t i j : Nat) (D : Data) (x : Nat) :=
  let E := J.diagonal D i j x
  let P := J.instanceOf E
  let side := fun T : Component => T.owns i (J.q+j) D
  let u := A.mem.transcript side E t (A.task J i j E)
  let b := bit (x.testBit (A.out J t i j E))
  join (J.m+1)
    (join (J.m+1) (join 2 u b) (BMM.negative P.d (P.X i)).length)
    (BMM.positive P.d (P.Y j)).length

def capacity (M t m : Nat) := M^t * 2 * (m+1) * (m+1)

theorem key_bound (hm : 0 < M) (J : Job) (t i j : Nat) (D : Data) (x : Nat) :
    A.key J t i j D x < capacity M t J.m := by
  unfold key capacity
  apply join_lt
  · apply join_lt
    · apply join_lt (A.mem.bound hm _ _ _ _)
      exact Nat.lt_succ_of_le (bit_le _)
    · apply Nat.lt_succ_of_le
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  · apply Nat.lt_succ_of_le
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem diagonal_above {J : Job} {t i j : Nat} {D : Data} {x y : Nat}
    (hi : i < J.q) (hj : j < J.q) (hc : A.ExactOn J t)
    (hx : clean ps i (J.q+j) (J.diagonal D i j x) = true)
    (hy : clean ps i (J.q+j) (J.diagonal D i j y) = true)
    (he : A.key J t i j D x = A.key J t i j D y) :
    ∀ k < J.m, x.testBit k = true → y.testBit k = true := by
  let X := J.diagonal D i j x
  let Y := J.diagonal D i j y
  let Z := plant D i (J.q+j) x (other J.m y)
  let side := fun T : Component => T.owns i (J.q+j) D
  have right (E : Data) : (BMM.positive J.m ((J.instanceOf E).Y j)).length < J.m+1 := by
    exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))
  have left (E : Data) : (BMM.negative J.m ((J.instanceOf E).X i)).length < J.m+1 := by
    exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))
  unfold key at he
  obtain ⟨he',hr⟩ := join_eq (right X) (right Y) he
  obtain ⟨he'',hl⟩ := join_eq (left X) (left Y) he'
  obtain ⟨ht,hb⟩ := join_eq (Nat.lt_succ_of_le (bit_le _)) (Nat.lt_succ_of_le (bit_le _)) he''
  have hle : (J.instanceOf X).start i = (J.instanceOf Y).start i := congrArg (i*J.m+·) hl
  have hre : (J.instanceOf X).stop j = (J.instanceOf Y).stop j := congrArg ((J.q+1+j)*J.m+·) hr
  have hlz : (J.instanceOf Z).start i = (J.instanceOf X).start i := by
    simp only [BMM.Problem.start,Z,X,Job.diagonal,Job.left_data hi]; rfl
  have hrz : (J.instanceOf Z).stop j = (J.instanceOf Y).stop j := by
    simp only [BMM.Problem.stop,Z,Y,Job.diagonal,Job.right_data]; rfl
  have hxy : A.task J i j Y = A.task J i j X := by rw [task,task,hle,hre]
  have hxz : A.task J i j Z = A.task J i j X := by rw [task,task,hlz,hrz,hre]
  have hs : interleave ps side X Y Z := splice hx hy
  change A.mem.transcript side X t (A.task J i j X) =
    A.mem.transcript side Y t (A.task J i j Y) at ht
  rw [hxy] at ht
  obtain ⟨e₁,e₂⟩ := A.mem.rectangle hs ht
  let z := A.out J t i j Z
  have hv : A.out J t i j X = z := by unfold z out; rw [hxz,e₂]
  have hw : A.out J t i j Y = z := by unfold z out; rw [hxy,hxz,← e₁,← e₂]
  change bit (x.testBit (A.out J t i j X)) = bit (y.testBit (A.out J t i j Y)) at hb
  rw [hv,hw] at hb
  intro k hk h
  cases h' : y.testBit k with
  | true => rfl
  | false =>
    have hp := (J.instanceOf Z).reduction hi hj (hc Z i j hi hj)
    have hit : (J.instanceOf Z).witness i j k := by
      unfold BMM.Problem.witness
      rw [show (J.instanceOf Z).X i = x.testBit from Job.left_data hi _ _ _ _,
        show (J.instanceOf Z).Y j = (other J.m y).testBit from Job.right_data _ _ _ _ _ _]
      exact ⟨hk,h,by simp [other_bit hk,h']⟩
    have hz : (J.instanceOf Z).witness i j z := hp.mp ⟨k,hit⟩
    obtain ⟨hzm,hx',hy'⟩ := hz
    change z < J.m at hzm
    rw [show (J.instanceOf Z).X i = x.testBit from Job.left_data hi _ _ _ _] at hx'
    rw [show (J.instanceOf Z).Y j = (other J.m y).testBit from Job.right_data _ _ _ _ _ _,
      other_bit hzm] at hy'
    simp at hy'
    simp [hx',hy',bit] at hb

theorem diagonal_unique {J : Job} {t i j : Nat} {D : Data} {x y : Nat}
    (hi : i < J.q) (hj : j < J.q) (hc : A.ExactOn J t)
    (hxm : x < 2^J.m) (hym : y < 2^J.m)
    (hx : clean ps i (J.q+j) (J.diagonal D i j x) = true)
    (hy : clean ps i (J.q+j) (J.diagonal D i j y) = true)
    (he : A.key J t i j D x = A.key J t i j D y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hm : k < J.m
  · have hl := A.diagonal_above hi hj hc hx hy he k hm
    have hr := A.diagonal_above hi hj hc hy hx he.symm k hm
    cases h : x.testBit k <;> cases g : y.testBit k <;> simp_all
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hm)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hxm hle),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hym hle)]

end Algorithm
end RangeMode.Mix
