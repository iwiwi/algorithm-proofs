module

public import Interval.LivePop

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree)
variable {τ : Domain}

def push (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T) (s : Frames τ) : Update τ :=
  let v := build w none t xs (current s)
  ⟨⟨r,v.patch⟩ :: s,1+v.work,1+v.heap,v.temp⟩

def carry (w : Params) (t : Tree τ) (r : Nat)
    (xs : Pool τ.T) : Frames τ → Update τ
  | [] => push w t r xs []
  | b :: bs =>
    if b.rank = r then
      let u := carry w t (r+1) (xs ++ b.items) bs
      ⟨u.frames,1+xs.length+b.patch.bag.cost+u.work,u.heap,
        max (3*(xs.length+b.patch.bag.count)) u.temp⟩
    else push w t r xs (b :: bs)

def allocated (d r : Nat) := (Direct.reserve d r + Direct.factor d)*2^r

def Carried (X : Times τ) (w : Params) (t : Tree τ) (r : Nat)
    (xs p : Pool τ.T) (s : Frames τ) (c : Nat) (u : Update τ) : Prop :=
  Layout w.w r u.frames ∧ weight u.frames = 2^r + weight s ∧
  ∃ q c', Chain X t 0 u.frames q c' ∧ q.Perm (xs ++ p) ∧
    u.work + block w*(c + fund w.w u.frames) ≤
      block w*(c' + fund w.w s + allocated w.w r + 2*(s.length+1)) ∧
    u.heap ≤ grants w u.frames ∧
    u.temp ≤ 3*(xs.length+p.length)

variable {X : Times τ} {w : Params} {t : Tree τ} {r c : Nat}
  {s : Frames τ} {xs p : Pool τ.T}

theorem push_cost {cl m k work : Nat} (size : k ≤ 2^r)
    (workLe : work ≤ buildTime w (Direct.height w.w) k m cl) :
    1+work ≤ block w*(2+Direct.factor w.w * 2^r+cl) := by
  let h := Direct.height w.w
  have raw : 1+4*h*k ≤ block w*(1+4*h*k) :=
    Nat.le_mul_of_pos_left _ (block_pos w)
  have q := Nat.add_le_add_left raw (block w*(1+8*min (h*k) m+cl))
  rw [← Nat.mul_add] at q
  have b : 1+8*min (h*k) m+cl+(1+4*h*k) ≤ 2+Direct.factor w.w * 2^r+cl := by
    have := Nat.mul_le_mul (show 12*h ≤ Direct.factor w.w by
      unfold h Direct.height Direct.factor; omega) size
    rw [Nat.mul_assoc] at this
    rw [Nat.mul_assoc 4]
    omega
  refine Nat.le_trans ?_ (Nat.le_trans q (Nat.mul_le_mul_left _ b))
  change work ≤ block w*(1+8*min (h*k) m+cl)+4*h*k at workLe
  omega

theorem rank_le {d : Nat} (space : 2^r + weight s < 2^(d+2)) : r ≤ d+1 := by
  by_cases h : d+2 ≤ r
  · have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  omega

theorem push_base (world : World w X) (short : t.height ≤ Direct.height w.w)
    (bal : t.balanced) (small : t.size ≤ 2*w.n)
    (chain : Chain X t (2^r) s p c) (lay : Layout w.w (r+1) s)
    (fit : Direct.Fits X t (xs ++ p)) (size : xs.length ≤ 2^r)
    (room : 2^r + weight s < 2^(w.w+2)) :
    Carried X w t r xs p s c (push w t r xs s) := by
  let q := arrange (xs++p)
  have perm := arrange_perm (xs++p)
  have reg := (fit.perm perm.symm).region chain.zone.axis (arrange_order fit.keys)
  obtain ⟨f, localPerm, orig⟩ := split_color fit.keys perm X
  have same : older X f q = p := (reg.older f).order.unique chain.zone.order orig
  have prev : Chain X t (0+2^r) s (older X f q) c := by rw [Nat.zero_add,same]; exact chain

  obtain ⟨cl,layer,bill,heap,tmp⟩ := build_ok world reg prev.index localPerm.symm short
    (Nat.le_refl _) bal
  rw [anchors_length,localPerm.length_eq] at heap
  rw [localPerm.length_eq] at bill tmp
  have used := heap.frame (nil_region reg.axis) reg bal small (r:=r) (by omega)
  have len := layer.here.payload.items (ord_jobs reg.order X f)
  refine ⟨⟨Nat.le_refl _,rank_le room,?_,lay⟩,rfl,
    q,cl+c,⟨reg,f,_,cl,c,prev,layer,?_,rfl⟩,perm,?_,?_,?_⟩
  · simp only [Frame.items,len,localPerm.length_eq]; exact size
  · rw [anchors_length]; exact Nat.le_add_right ..
  · have cost := push_cost size bill
    simp only [push,fund,allocated,Nat.add_mul,Nat.mul_add (block w)] at cost ⊢
    have : block w * 2 ≤ block w * (2*(s.length+1)) := Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [push,grants]; omega
  · simp only [push]; omega

end Interval.Live
