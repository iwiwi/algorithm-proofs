module

public import Fast.Redistribute

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

structure Parent (a : Inv.Scale) (q : Modulus) (base c k b : ℕ) (xs : List ℕ) : Prop where
  zone : Zone a base c k
  small : k ≤ q.s
  radix : 0 < b
  width : b*k ≤ q.R
  full : q.M ∣ c
  len : xs.length=k*c
  digits : Digits (b*k) xs
  fit : ∀ i, i<k → (bucket xs b i).length = c

structure ParentArgs (base c k b : ℕ) (r : Tape) : Prop where
  start : r 28=base
  cap : r 31=c
  arity : r 26=k
  radix : r 25=b

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b : ℕ} {xs ys : List ℕ}

theorem ParentArgs.set (p : ParentArgs base c k b r) (j z : ℕ) (hj : 31 < j ∨ j=29) :
    ParentArgs base c k b (put r j z) := by
  constructor <;> simp only [put_ne (show 25 ≠ j by omega),put_ne (show 26 ≠ j by omega),
    put_ne (show 28 ≠ j by omega),put_ne (show 31 ≠ j by omega),p.start,p.cap,p.arity,p.radix]

namespace Parent
variable (p : Parent a q base c k b xs)
include p

theorem bn : b ≤ q.R := (Nat.le_mul_of_pos_right _ p.zone.kp).trans p.width
theorem xn : xs.length ≤ a.N := p.len ▸ p.zone.ck
theorem bound : Digits q.R xs := fun _ e => (p.digits _ e).trans_le p.width

theorem valid : Digits k (classify b xs) := by
  intro y e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
  rw [Nat.div_lt_iff_lt_mul p.radix,mul_comm]
  exact p.digits _ hx

theorem size : q.M ∣ xs.length := by rw [p.len]; exact dvd_mul_of_dvd_right p.full _

theorem endAt : xs.length/q.M*q.M = xs.length := Nat.div_mul_cancel p.size

theorem full_words : xs.length/q.B*q.B=xs.length := by
  apply Nat.div_mul_cancel
  exact (dvd_mul_left q.B q.s).trans p.size

theorem job (hi : i < xs.length/q.M) :
    Job a q base c k b (xs.take (i*q.M)) (packet q.M xs i) := by
  have e := (Nat.mul_le_mul_right q.M hi).trans p.endAt.le
  have h' := e
  rw [Nat.succ_mul] at h'
  refine ⟨p.zone,p.small,p.radix,p.bn,by rw [packet_length]; omega,
    by rw [List.length_take]; have := p.xn; omega,?_,?_⟩
  · have h : Digits (b*k) (packet q.M xs i) := (p.digits.drop _).take _
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [Nat.div_lt_iff_lt_mul p.radix,mul_comm]
    exact h _ hx
  intro j hj
  rw [← packet_step]
  have he := p.fit j hj
  have u := bucket_append (xs.take ((i+1)*q.M)) (xs.drop ((i+1)*q.M)) b j
  rw [List.take_append_drop] at u
  rw [u,List.length_append] at he
  omega

theorem small_word (j : ℕ) : enc q.L (packet q.B xs j) < 2^q.W := by
  have h : Digits q.R (packet q.B xs j) := (p.bound.drop _).take _
  rw [q.Wrow,mul_comm, pow_mul]
  exact h.pack_bound q.Rp (packet_le _ _ _)

theorem packet_get (i : ℕ) (j : Fin q.s) :
    q.rows (packet q.M xs i) j = enc q.L (packet q.B xs (i*q.s+j.val)) := by
  rw [q.rows_packet (xs:=packet q.M xs i) ((p.bound.drop _).take _), packet,packet,packet,List.drop_take,
      List.drop_drop,List.take_take]
  have e : j.val*q.B+q.B ≤ q.M := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  rw [Nat.min_eq_left (by omega),Nat.add_mul,Slice.M,mul_assoc]

theorem packet_pos (hi : i < xs.length/q.M) (j : Fin q.s) :
    (i*q.s+j.val)*q.B < xs.length := by
  have e : i*q.s+j.val < (i+1)*q.s := by rw [Nat.succ_mul]; omega
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e q.Bp)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_right q.M hi).trans p.endAt.le

end Parent

def Saved (q : Modulus) (m : Heap) (xs : List ℕ) :=
  ∀ i, i*q.B < xs.length → m 4 i = enc q.L (packet q.B xs i)

theorem Saved.keep (p : Saved q m xs) (e : u 4=m 4) : Saved q u xs := by
  unfold Saved; rw [e]; exact p

def sizeE : E := E.reg 26*E.reg 31

theorem Parent.sizeEval (p : Parent a q base c k b xs) (ar : ParentArgs base c k b r) :
    Eval a.w a.s r m sizeE xs.length :=
  ((Eval.regEq ar.arity (a.small p.zone.kn)).mul
    (.regEq ar.cap (a.small p.zone.cn)) (a.small p.zone.ck)).change p.len.symm

end Fast.Tab
