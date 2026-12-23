module

public import Convolution.Regular

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {A B C I J : Type} [Model A] [Model B] [Model C] {n a b c d : I → Nat} {x : I → A} {xs : I → List B}
    {f : I → B → Int} {p q : I → Bool}

omit [Model A] in
theorem abs_sum {xs : List A} {f : A → Int} {b : Nat}
    (h : ∀ a ∈ xs, (f a).natAbs ≤ b) : (total xs f).natAbs ≤ xs.length * b :=
  Nat.le_trans (total_abs _ _) (mass_bound h)

omit [Model B] in
theorem ShortTable.cap (h : ShortTable n f) :
    ∃ a, Poly n a ∧ ∀ i z, (f i z).natAbs ≤ 2^a i := by
  obtain ⟨e,he⟩ := h
  refine ⟨_, ((Poly.base n).add (.const 2)).pow e, fun i z => ?_⟩
  exact Nat.le_trans (bits_pow_bound _) (Nat.pow_le_pow_right (by decide) (he (i,z)))

omit [Model B] in
theorem ShortTable.ofBound (s : Small n a) (h : ∀ i z, (f i z).natAbs ≤ a i) :
    ShortTable n f := Small.int ((s.reindex Prod.fst).le fun p => h p.1 p.2)

omit [Model B] in
theorem Small.sum {g : I → B → Int} (l : Small n (fun i => (xs i).length))
    (h : Small (fun u : AtList xs => n u.1) (fun u => g u.1 u.2.val)) :
    Small n (fun i => total (xs i) (g i)) := by
  obtain ⟨e,he⟩ := h
  apply Small.int
  apply (l.mul (.pow2 (((Poly.base n).add (.const 2)).pow e))).le
  intro i
  apply abs_sum
  exact fun z hz => Nat.le_trans (bits_pow_bound _)
    (Nat.pow_le_pow_right (by decide) (he ⟨i,z,hz⟩))

theorem Small.cond [Sized B] {u v : I → B} (p : I → Bool)
    (hu : Small n u) (hv : Small n v) :
    Small n (fun i => if p i then u i else v i) :=
  (Poly.add hu hv).mono fun i => by
    dsimp only
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _

def Known.choose [Sized B] {u v : I → B} (h : Fast n x p)
    (hu : Known n x u) (hv : Known n x v) :
    Known n x (fun i => if p i then u i else v i) :=
  ⟨h.choose hu.fast hv.fast,Small.cond p hu.small hv.small⟩

def Fast.and (hp : Fast n x p) (hq : Fast n x q) :
    Fast n x (fun i => p i && q i) :=
  (hp.choose hq (Known.bool _ false)).change fun i => by cases p i <;> simp

def Fast.or (hp : Fast n x p) (hq : Fast n x q) :
    Fast n x (fun i => p i || q i) :=
  (hp.choose (Known.bool _ true) hq).change fun i => by cases p i <;> simp

def Fast.not (hp : Fast n x p) : Fast n x (fun i => !(p i)) :=
  (hp.choose (Known.bool _ false) (Known.bool _ true)).change fun i => by cases p i <;> simp

def Fast.xor (hp : Fast n x p) (hq : Fast n x q) :
    Fast n x (fun i => p i ^^ q i) :=
  (hp.choose hq.not hq).change fun i => by cases p i <;> simp

def Known.lt (ha : Known n x a) (hb : Known n x b) :
    Fast n x (fun i => decide (a i < b i)) :=
  (hb.le ha).not.change fun i => by by_cases e : a i < b i <;> simp [e, Nat.not_le.mpr, Nat.le_of_not_gt]

def Fast.read [Sized B] (hf : Fast n x f) (hs : ShortTable n f)
    {a : I → B} (ha : Known n x a) :
    Known n x (fun i => f i (a i)) :=
  (hf.get ha).see (hs.read _)

def ShortRows.arg [Sized B] (hs : ShortRows n xs) (x : I → A) :
    Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => p.2.val) := (Fast.id _).snd.see hs

def Known.indices (ha : Known n x a) :
    Known (fun p : AtList (fun i => List.range (a i)) => n p.1)
      (fun p => (x p.1,p.2.val)) (fun p => p.2.val) :=
  (ShortRows.range ha.small).arg x

def Known.tab {g : I → Nat → Int} (ha : Known n x a)
    (off : ∀ i z, a i ≤ z → g i z = 0)
    (hf : Known (fun p : AtList (fun i => List.range (a i)) => n p.1)
      (fun p => (x p.1,p.2.val)) (fun p => g p.1 p.2.val)) :
    Work n x g a :=
  (Batch.range ha).table (ShortRows.range ha.small) ha.small (fun _ => List.nodup_range)
    (fun i z hz => off i z (Nat.le_of_not_gt fun h => hz (List.mem_range.mpr h))) hf

def Work.both {y : I → B} {z : I → C}
    (hy : Work n x y a) (hz : Work n x z a) :
    Work n x (fun i => (y i,z i)) a := hy.kpair hz (.refl _ _) (.refl _ _)

theorem Within.mono (ha : Within n a b) (h : ∀ i, c i ≤ a i) : Within n c b :=
  (Within.by_le h).trans ha

theorem Within.times (h : Within n a b) (c : Nat) :
    Within n (fun i => c * a i) b :=
  (h.factor (.const c)).mono fun _ => Nat.le_of_eq (Nat.mul_comm ..)

theorem Within.reindex (h : Within n a b) (p : J → I) :
    Within (fun j => n (p j)) (fun j => a (p j)) (fun j => b (p j)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun j => he (p j)⟩

end MSSC
