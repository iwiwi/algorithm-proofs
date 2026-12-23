module

public import Convolution.Rate.Deterministic

@[expose] public section
set_option autoImplicit false

/-!
Generating the primes costs at most a quadratic search in their upper
endpoint. All powers, including the phase updates, use charged integer
operations on numbers of polynomial bit length.
-/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n N k p L m t : I → Nat} {x : I → A} {W : I → Weights}

def Param.extra (h : Param n x N) :
    Param n x (fun z => extraBits (N z)) :=
  (Param.const _ 20).add ((Param.const _ 4).mul ((h.add (.const _ 2)).known.bitSize))

def Param.ceiling (h : Param n x N) (g : Param n x k) :
    Known n x (fun z => MSSC.ceiling (N z) (k z)) :=
  (g.add h.extra).pow2

def Known.divisor (h : Known n x p) (d : Known n x t) :
    Fast n x (fun z => decide (2 ≤ t z) && decide (p z % t z = 0)) := by
  have he := (Known.nat _ 2).le d
  have hs := Known.choose he d (.nat _ 1)
  have hm := h.mod hs (by intro z; simp; split <;> omega)
  apply (he.and (hm.eq (.nat _ 0))).change
  intro z; by_cases hg : 2 ≤ t z <;> simp [hg]

def Known.primality (h : Known n x p) :
    Work n x (fun z => primeTest (p z)) p := by
  let f z d := decide (2 ≤ d) && decide (p z % d = 0)
  have hu := (Batch.range h).filter (f := f)
    ((h.member _).divisor ((ShortRows.range h.small).arg x))
  have hv := ((Known.nat _ 2).le h).work p
  exact (hv.both hu.code).finish ((Fast.id _).fst.and (Fast.id _).snd.empty)

def Known.primes (h : Known n x p) (hp : ∀ z, 0 < p z) :
    Batch n x (fun z => MSSC.primes (p z)) (fun z => p z * p z) := by
  have he := (Batch.range h).grow
    (.by_le fun z => Nat.le_mul_of_pos_left _ (hp z))
  apply he.select (f := fun _ => primeTest) (w := fun z _ => p z)
    (((ShortRows.range h.small).arg x).primality.weaken
      (fun u => Nat.le_of_lt (List.mem_range.mp u.2.property)))
  exact .by_le fun _ => by simp [mass_const]

def pool_work (h : Param n x N) (g : Param n x k) :
    Batch n x (fun z => pool (N z) (k z))
      (fun z => ceiling (N z) (k z) * ceiling (N z) (k z)) := by
  have hp := h.ceiling g
  have hd := hp.primes (fun _ => Nat.pow_pos (by decide))
  have hr := (ShortRows.range hp.small).filter (fun _ => primeTest)
  exact hd.filter (f := fun z p => decide (2^k z ≤ p)) ((g.pow2.member _).le (hr.arg x))

def Known.geom (h : Known n x t) (g : Param n x m) :
    Known n x (fun z => MSSC.geom (t z) (m z)) := by
  let l z := List.range (m z)
  have hl := Known.rangeList g.fast g.poly
  have hi : Param (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => z.2.val) :=
    ⟨(Fast.id _).snd,(g.poly.reindex Sigma.fst).mono fun z =>
      Nat.le_of_lt (List.mem_range.mp z.2.property)⟩
  have hj := hi.add (.const _ 1)
  exact hl.map (f := fun z j => t z ^ (j+1)) ((h.member l).pow hj.fast hj.poly)

def Known.bump (h : Known n x W) (hl : Known n x L) (ht : Known n x t) :
    Known n x (fun z => MSSC.bump (W z) (L z) (t z)) := by
  have hg := ht.geom ⟨h.length.fast,h.small.length⟩
  have hz := h.zip hg (.nat _ 0) (.nat _ 0)
  have ha := ShortRows.arg hz.small.items x
  apply (hz.map (f := fun z p => p.1 + L z*p.2)
    (ha.fst.add ((hl.member _).mul ha.snd))).change
  intro z
  simp [MSSC.bump,List.zip_eq_zipWith,List.map_zipWith]

theorem Chart.legal.of_drop {q : Chart} {k : Nat} {l : List Nat} (h : q.legal k l) (j : Nat) :
    q.legal k (l.drop j) := fun p hp => h p (List.mem_of_mem_drop hp)

theorem Chart.legal.of_tail {q : Chart} {k : Nat} {l : List Nat} (h : q.legal k l) :
    q.legal k l.tail := fun p hp => h p (List.mem_of_mem_tail hp)

theorem Chart.legal.of_cons {q : Chart} {k p : Nat} {l : List Nat} (h : q.legal k l)
    (hp : p ∈ q.primesFor k) : q.legal k (p::l) :=
  List.forall_mem_cons.mpr ⟨hp,h⟩

theorem zipWith_bound (f : Nat → Nat → Nat) {a b : List Nat} {N : Nat}
    (h : ∀ v ∈ a, ∀ u ∈ b, f v u ≤ N) :
    ∀ w ∈ a.zipWith f b, w ≤ N := by
  induction a generalizing b with
  | nil => simp
  | cons v a ih =>
    cases b with
    | nil => simp
    | cons u b =>
      rw [List.zipWith_cons_cons,List.forall_mem_cons]
      exact ⟨h _ (List.mem_cons_self ..) _ (List.mem_cons_self ..),
        ih fun w hw y hy => h _ (List.mem_cons_of_mem _ hw) _ (List.mem_cons_of_mem _ hy)⟩

theorem Frame.weigh_size {a : Frame} {l : List Nat} (h : a.q.legal a.k l)
    (he : l.length ≤ a.i) :
    ∀ v ∈ a.weigh l, v ≤ l.length * ((a.q.limit a.k)^a.i * (a.q.limit a.k)^a.m) := by
  let Q := a.q.limit a.k
  have hp : 0 < Q := Nat.pow_pos (by decide)
  induction l with
  | nil => simp [weigh,List.mem_replicate]
  | cons p l ih =>
    have hg : a.q.legal a.k l := fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hi : l.length ≤ a.i := Nat.le_trans (by simp) he
    have ht : a.pick l.prod (a.weigh l) p < Q :=
      Nat.lt_trans (pick_lt _ _ _ (h.prime _ (List.mem_cons_self ..)).pos)
        (Chart.prime_limits (h _ (List.mem_cons_self ..))).2.2
    rw [weigh,update,bump,List.length_cons,Nat.succ_mul]
    apply zipWith_bound
    intro v hv u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have hj' := List.mem_range.mp hj
    rw [weigh_length] at hj'
    exact Nat.add_le_add (ih hg hi v hv)
      (Nat.mul_le_mul (Nat.le_trans hg.upper (Nat.pow_le_pow_right hp hi))
        (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt ht) _)
          (Nat.pow_le_pow_right hp hj')))

end MSSC
