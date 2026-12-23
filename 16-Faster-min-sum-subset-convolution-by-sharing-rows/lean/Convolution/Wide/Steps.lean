module

public import Convolution.Wide.Rates

@[expose] public section
set_option autoImplicit false

/-! Loops with a separately charged body. The bit length of the counter
is polynomial in the size parameter. Its value need not be. -/

namespace MSSC.Wide

variable {A B I : Type} [Model A] [Model B] {n b k t r : I → Nat} {x : I → A}

def steps (s : I → Nat → B) (hr : Work n x r t) (hs : Small n r)
    (h0 : Work n x (fun i => s i 0) t)
    (body : Work (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
      (fun p => s p.1 (p.2.val+1)) (fun p => k p.1))
    (count : Within n r t) (bill : Within n (fun i => r i * k i) t) :
    Work n x (fun i => s i (r i)) t := by
  apply ((Work.id x).kpair (hr.both h0) ((Poly.const 1).within _) (.refl _ _)).thenDo
  apply (Work.loop (s := s) (t := fun i _ => k i) body).budget
  apply (bill.add (count.factor hs.bits_nat)).mono
  intro i
  apply Nat.le_trans (mass_bound (b := k i + bits (r i)) ?_)
  · simp [Nat.mul_add]
  · exact fun j h => Nat.add_le_add_left (bits_mono (Nat.le_of_lt (List.mem_range.mp h))) _

def linear {f : Int → Int → Int} (a : Arith f) (ha : ∀ u v, a.label.cost u v = u+v)
    {u v : I → Int} (hu : Fast n x u) (hv : Fast n x v)
    (bu : Within n (fun i => bits (u i).natAbs) t) (bv : Within n (fun i => bits (v i).natAbs) t) :
    Work n x (fun i => f (u i) (v i)) t := by
  apply (hu.pair hv).before
  apply (Work.atom _ (.arith a)).budget
  simp only [ha]
  exact bu.add bv

theorem bit_bound {u : Int} {b : Nat} (hu : u.natAbs ≤ 2^b) : bits u.natAbs ≤ b+2 := by
  apply Nat.le_trans (bits_mono hu)
  simp [bits]

theorem bit_cost {u : I → Int} (h : ∀ i, (u i).natAbs ≤ 2^b i)
    (hb : Within n b k) : Within n (fun i => bits (u i).natAbs) k :=
  (hb.add ((Poly.const 2).within _)).mono (fun _ => bit_bound (h _))

def pow (hr : Known n x r) (hp : ∀ i, 0 < k i) (h : Within n r k) :
    Work n x (fun i => (2:Int)^r i) (fun i => k i ^ 2) := by
  let s (_ : I) (j : Nat) := (2:Int)^j
  have hk : Within n k (fun i => k i ^ 2) :=
    .by_le fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _
  have h0 : Work n x (fun i => s i 0) (fun i => k i ^ 2) :=
    ((Fast.lit x 1).work _).change (fun _ => by simp [s])
  apply steps (k := k) s (hr.fast.work _) hr.small h0 _ (h.trans hk)
  · simp only [Nat.pow_two]
    exact h.product (.refl _ _) hp hp
  · let X := fun p : Tick r => (x p.1,p.2.val,s p.1 p.2.val)
    have u := (Fast.id (n := fun p => n p.1) X).snd.snd
    have hv : Within (fun p : Tick r => n p.1)
        (fun p => bits (s p.1 p.2.val).natAbs) (fun p => k p.1) := by
      apply bit_cost (b := fun p => p.2.val)
      · intro p; simp [s,Int.natAbs_pow]
      · exact (h.reindex Sigma.fst).mono fun p => Nat.le_of_lt p.2.isLt
    exact (linear .add (fun _ _ => rfl) u u hv hv).change
      fun _ => by simp only [X,s,Int.pow_succ]; omega

end MSSC.Wide
