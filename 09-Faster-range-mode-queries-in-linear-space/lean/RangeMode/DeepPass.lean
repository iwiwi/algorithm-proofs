module

public import RangeMode.DeepStep

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Sim

def miss (p : Sim) (x y S : Vec) :=
  total p.A (fun r => dist p.t (S r) (segment p.t r x) (segment p.t r y))

def all (p : Sim) : Vec := fun _ => maskWord p.t (fun _ => true)

structure Live (p : Sim) (x y S : Vec) : Prop where
  bound : ∀ r < p.A, S r < 2^p.t
  covers : ∀ r < p.A, ∀ a < p.t, x (pair p.t r a) = y (pair p.t r a) → marked (S r) a

def Equal (p : Sim) (x y S : Vec) :=
  ∀ r < p.A, ∀ a < p.t, marked (S r) a = decide (x (pair p.t r a) = y (pair p.t r a))

theorem all_live (p : Sim) (x y : Vec) : p.Live x y p.all :=
  ⟨fun _ _ => maskWord_lt _ _,fun _ _ _ h _ => maskWord_at h _⟩

theorem start (p : Sim) (x y : Vec) : p.miss x y p.all ≤ p.D := by
  apply total_bound; intro r _
  unfold dist distance weight
  simpa only [Nat.mul_one] using total_bound (n := p.t)
    (fun i _ => bit_le (neqMask (fill (p.all r) 0 (segment p.t r x))
      (fill (p.all r) 0 (segment p.t r y)) i))

def shrink (p : Sim) (w z : Nat) (x y S : Vec) : Vec :=
  fun r => prune p.t (S r) (segment p.t r (p.tag w z x)) (segment p.t r (p.tag w z y))

theorem at_shrink {p : Sim} {r a : Nat} (ha : a < p.t) (w z : Nat) (x y S : Vec) :
    marked (p.shrink w z x y S r) a =
      (marked (S r) a && decide (p.tag w z x (pair p.t r a) = p.tag w z y (pair p.t r a))) :=
  maskWord_at ha _

theorem live_next {p : Sim} {x y S : Vec} (h : p.Live x y S) (w z : Nat) :
    p.Live x y (p.shrink w z x y S) := by
  refine ⟨fun _ _ => maskWord_lt _ _,?_⟩
  intro r hr a ha he
  rw [at_shrink ha,h.covers r hr a ha he]
  simp [tag,he]

theorem last {p : Sim} {x y S : Vec} (h : p.Live x y S) (z : Nat) :
    p.Equal x y (p.shrink p.t z x y S) := by
  intro r hr a ha
  rw [at_shrink ha]
  simp only [tag,ite_true]
  by_cases he : x (pair p.t r a) = y (pair p.t r a)
  · simp [he,h.covers _ hr _ ha he]
  · simp [he]

theorem miss_next (p : Sim) (w z : Nat) (x y S : Vec) :
    p.miss x y (p.shrink w z x y S) ≤ errors p.t w p.D x y z := by
  rw [errors,D,Corner.grid_total]
  apply total_le; intro r _
  apply count_le; intro a ha
  simp only [neqMask,fill,segment,at_shrink ha,decide_eq_true_eq,agreeErr]
  intro h
  split at h
  · rename_i hv
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2
    unfold tag at he
    split at he
    · contradiction
    · exact ⟨h,he⟩
  · contradiction

theorem shrunk {p : Sim} {x y : Vec} (hx : Bounded p.D p.t x)
    (hy : Bounded p.D p.t y) {w : Nat} (hw : w ≤ p.t) (S : Vec) :
    let z := seed p.t w p.D x y
    2^w * p.miss x y (p.shrink w z x y S) ≤ 6*p.D :=
  Nat.le_trans (Nat.mul_le_mul_left _ (p.miss_next w _ _ _ _)) (seed_ok hw hx hy)

theorem dist_le (p : Sim) (w z : Nat) (x y S : Vec) (r : Nat) :
    dist p.t (S r) (segment p.t r (p.tag w z x)) (segment p.t r (p.tag w z y)) ≤
    dist p.t (S r) (segment p.t r x) (segment p.t r y) := by
  apply count_le; intro i _
  simp only [neqMask,fill,segment]
  split
  · intro hn; apply decide_eq_true; intro h; apply of_decide_eq_true hn; simp only [tag,h]
  · exact id

/-- Materialize one word per block. The scalar work sums the w-chunk
rescues only where the lookup actually fails. -/
def pass (p : Sim) (w : Nat) (m : Mem) (i j : Nat) (S : Vec) : Work Vec :=
  let v := fun r => p.doStep w m i j r (S r)
  ⟨fun r => (v r).val,128+total p.A (fun r => 128+(v r).time)⟩

theorem pass_spec {p : Sim} {w i j : Nat} {X Y : Book} {m : Mem} {S : Vec}
    (hw : p.Width w) (hx : p.Fits X) (hy : p.Fits Y)
    (hm : Agrees (p.stepSize w) m (p.stepImage w X Y))
    (hi : i < p.G) (hj : j < p.G) (hs : p.Live (X i) (Y j) S)
    (hsmall : w*w*p.miss (X i) (Y j) S ≤ 1024*p.D) :
    let u := p.pass w m i j S
    p.Live (X i) (Y j) u.val ∧ 2^w*p.miss (X i) (Y j) u.val ≤ 6*p.D ∧
    (w = p.t → p.Equal (X i) (Y j) u.val) ∧
    u.time ≤ 128+66000*p.A := by
  let z := p.seedAt w X Y i j
  let u := p.pass w m i j S
  have he (r : Nat) (hr : r < p.A) := doStep_spec hw hx hy hm hi hj hr (hs.bound _ hr)
  have hv (r : Nat) (hr : r < p.A) :
      u.val r = p.shrink w z (X i) (Y j) S r := (he r hr).1
  have hu := live_next hs w z
  refine ⟨⟨fun r hr => by change u.val _ < _; rw [hv r hr]; exact hu.bound r hr,
    fun r hr a ha e => by change marked (u.val _) _ = _; rw [hv r hr]; exact hu.covers _ hr _ ha e⟩,
    ?_,?_,?_⟩
  · have hd : p.miss (X i) (Y j) u.val =
        p.miss (X i) (Y j) (p.shrink w z (X i) (Y j) S) :=
      total_congr fun r hr => by rw [hv r hr]
    rw [hd]
    exact shrunk (hx i hi) (hy j hj) hw.hi S
  · intro e r hr a ha
    rw [hv r hr,e]
    exact last hs z r hr a ha
  · let f := fun r => 128+(p.doStep w m i j r (S r)).time
    let g := fun r => dist p.t (S r) (segment p.t r (X i)) (segment p.t r (Y j))
    have hb (r : Nat) (hr : r < p.A) : f r*p.t ≤ 384*p.t + (64*w*w)*g r := by
      have hd := Nat.le_trans (he r hr).2 (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (p.dist_le w z (X i) (Y j) S r)) _)
      unfold f g; rw [Nat.add_mul]; omega
    have hh := total_le hb
    rw [Corner.sum_times,total_add _ (fun _ => 384*p.t),total_const _ (384*p.t),total_scale,Nat.mul_left_comm p.A 384,
      Nat.mul_assoc 64 w w,Nat.mul_assoc 64] at hh
    change w*w*total p.A g ≤ 1024*(p.A*p.t) at hsmall
    change 128+total p.A f ≤ _
    apply Nat.add_le_add_left
    apply Nat.le_of_mul_le_mul_right _ p.ht
    rw [Nat.mul_assoc]; omega

end Sim

end RangeMode.Deep
