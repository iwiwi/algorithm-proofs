module

public import Convolution.Recursion

@[expose] public section
set_option autoImplicit false

/-! Construction and access bounds for explicit integer tables. -/

namespace MSSC
variable {A B C D I J : Type} [Model A] [Model B] [Model C] [Model D] {n a b c d : I → Nat} {x : I → A} {xs : I → List B}
         {v : I → C} {y : I → B}

/-- An enumerated list with a time bound and a bound on its number of records. -/
structure Batch (n : I → Nat) (x : I → A) (xs : I → List B) (b : I → Nat) where
  code : Work n x xs b
  count : Within n (fun i => (xs i).length) b

/-- All individual records in this list have polynomial bit length. -/
def ShortRows [Sized B] (n : I → Nat) (xs : I → List B) :=
  Small (fun p : AtList xs => n p.1) (fun p => p.2.val)

/-- Uniform bit length of a numerical array, including its default. -/
def ShortTable (n : I → Nat) (f : I → B → Int) :=
  Small (fun p : I × B => n p.1) (fun p => f p.1 p.2)

omit [Model B] in
theorem ShortTable.read {f : I → B → Int} (hf : ShortTable n f) (u : I → B) :
    Small n (fun i => f i (u i)) := Small.reindex hf (fun i => (i, u i))

omit [Model B] in
theorem ShortTable.pull {f : I → B → Int} (hf : ShortTable n f) (p : J → I) :
    ShortTable (fun j => n (p j)) (fun j => f (p j)) :=
  Small.reindex hf (fun z : J × B => (p z.1, z.2))

theorem ShortRows.pull [Sized B] (h : ShortRows n xs) (p : J → I) :
    ShortRows (fun j => n (p j)) (fun j => xs (p j)) :=
  Small.reindex h (fun q : AtList (fun j => xs (p j)) => ⟨p q.1,q.2⟩)

theorem ShortRows.at_mem [Sized B] (h : ShortRows n xs) (e : ∀ i, y i ∈ xs i) :
    Small n y := Small.reindex h (fun i => ⟨i,y i,e i⟩)

omit [Model B] in
theorem ShortRows.image [Sized C] {f : I → B → C}
    (hf : Small (fun p : AtList xs => n p.1) (fun p => f p.1 p.2.val)) :
    ShortRows n (fun i => (xs i).map (f i)) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d, fun ⟨i,z,h⟩ => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact hd ⟨i,a,ha⟩

theorem ShortRows.filter [Sized B] (h : ShortRows n xs) (f : I → B → Bool) :
    ShortRows n (fun i => (xs i).filter (f i)) := by
  apply Small.reindex h (fun p : AtList (fun i => (xs i).filter (f i)) => ⟨p.1,p.2.val,(List.mem_filter.mp p.2.property).1⟩)

theorem ShortRows.range (h : Small n a) : ShortRows n (fun i => List.range (a i)) :=
  (h.reindex Sigma.fst).le (fun p => Nat.le_of_lt (List.mem_range.mp p.2.property))

def Batch.pull (h : Batch n x xs b) (p : J → I) :
    Batch (fun j => n (p j)) (fun j => x (p j)) (fun j => xs (p j)) (fun j => b (p j)) := by
  refine ⟨h.code.pull p,?_⟩
  obtain ⟨d,hd⟩ := h.count
  exact ⟨d,fun j => hd (p j)⟩

def Batch.grow (h : Batch n x xs a) (h' : Within n a b) : Batch n x xs b :=
  ⟨h.code.budget h',h.count.trans h'⟩

def Batch.range (h : Known n x a) : Batch n x (fun i => List.range (a i)) a :=
  ⟨h.range, .by_le fun _ => by simp⟩

def Batch.nil (x : I → A) (B : Type) [Model B] (b : I → Nat) :
    Batch n x (fun _ => ([] : List B)) b :=
  ⟨(Fast.nil _ _).work _, .by_le fun _ => Nat.zero_le _⟩

def Batch.fast (h : Fast n x xs) : Batch n x xs (fun i => (xs i).length) :=
  ⟨h.work _, .refl _ _⟩

def Batch.bind {v : I → C} (h : Work n x v b) (hy : Batch n v xs b) :
    Batch n x xs b := ⟨h.thenDo hy.code,hy.count⟩

def Batch.map {f : I → B → C} (h : Batch n x xs b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Batch n x (fun i => (xs i).map (f i)) b :=
  ⟨h.code.eachFast h.count hf, by simp only [List.length_map]; exact h.count⟩

def Batch.filter {f : I → B → Bool} (h : Batch n x xs b)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Batch n x (fun i => (xs i).filter (f i)) b :=
  ⟨h.code.filter h.count hf,(Within.by_le fun _ => List.length_filter_le _ _).trans h.count⟩

def Batch.flat {f : I → B → List C} {w : I → B → Nat} (h : Batch n x xs b)
    (hf : Batch (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hw : Within n (fun i => mass (xs i) (w i)) b) :
    Batch n x (fun i => (xs i).flatMap (f i)) b := by
  have hd : Within n (fun i => mass (xs i) (fun u => w i u + 1)) b := by
    simp only [mass_add, mass_const, Nat.mul_one]
    exact hw.add h.count
  have he : Within n (fun i => ((xs i).flatMap (f i)).length) b := by
    apply Within.trans _ hd
    obtain ⟨r,hr⟩ := hf.count
    refine ⟨r, fun i => ?_⟩
    dsimp only
    rw [length_bind,Nat.mul_add,← mass_mul_left]
    exact Nat.le_trans (mass_le fun z hz => hr ⟨i,z,hz⟩) (Nat.le_add_right _ _)
  exact ⟨h.code.concat (w := w) hf.code hd (h.count.add he),he⟩

theorem Batch.mass_cost {w : I → B → Nat} (h : Batch n x xs b)
    (hp : Poly (fun p : AtList xs => n p.1) (fun p => w p.1 p.2.val)) :
    Within n (fun i => mass (xs i) (w i)) b := by
  obtain ⟨e,he⟩ := hp
  apply Within.trans _ (h.count.factor (((Poly.base n).add (.const 2)).pow e))
  exact .by_le fun i => mass_bound (fun z hz => he ⟨i,z,hz⟩)

def Batch.group [Sized B] [DecidableEq B] {as : I → List (B × C)}
    (h : Batch n x as b)
    (hk : Small (fun p : AtList as => n p.1) (fun p => p.2.val.1)) :
    Work n x (fun i => group (as i)) b := by
  apply h.code.thenDo
  exact (Work.group _ Sized.law).budget (h.mass_cost ((Poly.add hk (.const 1))))

theorem maxInput_le {T : Type} {l : List (T × Int)} {k : Nat}
    (h : ∀ p ∈ l, bits p.2.natAbs ≤ k) : maxInput l ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact Nat.max_le.mpr ⟨h a (by simp),ih (fun p hp => h p (List.mem_cons_of_mem a hp))⟩

def Batch.scatter [Sized B] [DecidableEq B] {as : I → List (B × Int)}
    (h : Batch n x as b) (hs : ShortRows n as)
    (hl : Small n (fun i => (as i).length)) :
    Work n x (fun i => MSSC.scatter (as i)) b := by
  apply h.code.thenDo
  apply (Work.scatter _ Sized.law).budget
  apply h.mass_cost
  have hm : Poly n (fun i => maxInput (as i)) := by
    obtain ⟨d,hd⟩ := Small.snd hs
    exact ⟨d,fun i => maxInput_le (fun p hp => hd ⟨i,p,hp⟩)⟩
  exact (Poly.add (Small.fst hs) ((hm.add hl.bits_nat).reindex Sigma.fst)).pow 2

theorem Small.ofWithin (h : Within n a b) (hb : Small n b) : Small n a := by
  obtain ⟨e,he⟩ := h
  exact (((((Poly.base n).add (.const 2)).pow e).small).mul
    (hb.add (.const 1))).le he

def Batch.table [Sized B] [DecidableEq B] {f : I → B → Int}
    (h : Batch n x xs b) (hs : ShortRows n xs) (hb : Small n b)
    (hn : ∀ i, (xs i).Nodup) (hoff : ∀ i u, u ∉ xs i → f i u = 0)
    (hf : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Work n x f b := by
  let g := fun i u => (u, f i u)
  have h' := h.map (f := g) ((Fast.id _).snd.pair hf.fast)
  apply (h'.scatter (ShortRows.image ((Small.pair hs hf.small)))
    (Small.ofWithin h'.count hb)).change
  intro i
  funext u
  rw [tabulate (hn i) (f i)]
  split
  · rfl
  · exact (hoff i u ‹_›).symm

def Batch.array [Sized B] [DecidableEq B] {f : I → B → Int}
    (h : Batch n x xs b) (hs : ShortRows n xs) (hb : Small n b)
    (hf : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val)) :
    Work n x (fun i => MSSC.scatter ((xs i).map (fun u => (u, f i u)))) b := by
  have h' := h.map (f := fun i u => (u, f i u)) ((Fast.id _).snd.pair hf.fast)
  exact h'.scatter (ShortRows.image (Small.pair hs hf.small)) (Small.ofWithin h'.count hb)

omit [Model B] in
/-- Lists of a priori fixed length are built explicitly. -/
def Work.fixed (l : List B) (f : I → B → C)
    (h : ∀ z ∈ l, Work n x (fun i => f i z) b) :
    Work n x (fun i => l.map (f i)) b := by
  cases l with
  | nil => exact (Fast.nil _ _).work b
  | cons u l =>
    have hu := h u (by simp)
    have hl := Work.fixed l f (fun a ha => h a (by simp [ha]))
    exact (hu.kpair hl (.refl _ _) (.refl _ _)).finish (Work.cons _ _)

omit [Model B] in
def Known.fixedSum (l : List B) (f : I → B → Int)
    (h : ∀ z ∈ l, Known n x (fun i => f i z)) :
    Known n x (fun i => total l (f i)) := by
  cases l with
  | nil => exact Known.int x 0
  | cons u l =>
    exact ((h u (by simp)).iadd (Known.fixedSum l f fun a ha => h a (by simp [ha]))).change
      (fun _ => by simp)

def Fast.pick (j : Nat) (h : Fast n x xs) (d : Fast n x y) :
    Fast n x (fun i => (xs i)[j]?.getD (y i)) := by
  induction j generalizing xs with
  | zero => exact (h.head d).change fun i => by cases xs i <;> rfl
  | succ j ih => exact (ih h.tail).change fun i => by simp [List.getElem?_tail]

end MSSC
