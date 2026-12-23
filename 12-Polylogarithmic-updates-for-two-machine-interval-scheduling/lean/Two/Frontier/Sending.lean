module
public import Two.Frontier.Supply
public import Two.Frontier.Direct

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Parcel

variable {I J : Type} {D : Context I} {E : Context J} {j : J → I}
  {m n p q : I → Nat} {P : I → Int} {s : I → Change Keys} {r k : I → Keys}
  {a b c d : I → Parcel} {f : I → Change (Int → Int)}

/-- A growing register. Both snapshots are available for point operations. -/
structure Register (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (s : I → Change Keys) where
  grows : ∀ i, (s i).Grows (P i)
  first : SetRead δ D (fun i => (s i).src)
  last : SetRead δ D (fun i => (s i).dst)
  added : Batch δ D m (fun i => (s i).dst.diff (s i).src)

def Register.left (z : Register δ D m P s) : SetRead δ D (fun i => (s i).src) :=
  z.first.raiseTo _ (by omega)

def Register.right (z : Register δ D m P s) : SetRead δ D (fun i => (s i).dst) :=
  z.last.raiseTo _ (by omega)

def Register.atCtx (z : Register δ D m P s) (e : Access E D j) :
    Register δ E (fun i => m (j i)) (fun i => P (j i)) (fun i => s (j i)) :=
  ⟨fun _ => z.grows _,Stored.atCtx z.first e,Stored.atCtx z.last e,z.added.atCtx e⟩

def Register.adjust (z : Register δ D m P s) (e : Budget D n m) :
    Register δ D n P s := ⟨z.grows,z.first,z.last,z.added.adjust e⟩

/-- Least preimages compose in the opposite order. -/
theorem lower_compose {P y : Int} {a b : Int → Int} (hp : 0 < P)
    (u : Circle P a) (v : Circle P b) :
    lower P (fun x => b (a x)) y = lower P a (lower P b y) := by
  have h (t : Int) : lower P (fun x => b (a x)) y ≤ t ↔ lower P a (lower P b y) ≤ t := by
    rw [lower_le hp (u.cat v),lower_le hp u,lower_le hp v]
  exact Int.le_antisymm ((h _).mpr (Int.le_refl _)) ((h _).mp (Int.le_refl _))

theorem lower_minimum {P y : Int} {a b : Int → Int} (hp : 0 < P)
    (u : Circle P a) (v : Circle P b) :
    lower P (fun x => min (a x) (b x)) y = max (lower P a y) (lower P b y) := by
  have h (t : Int) : lower P (fun x => min (a x) (b x)) y ≤ t ↔
      max (lower P a y) (lower P b y) ≤ t := by
    rw [lower_le hp (u.min v),Int.max_le,lower_le hp u,lower_le hp v]
    omega
  exact Int.le_antisymm ((h _).mpr (Int.le_refl _)) ((h _).mp (Int.le_refl _))

section
variable {a b : I → Int → Int}

def Fibre.compose (hp : ∀ i, 0 < P i) (x : Fibre δ D P a) (y : Fibre δ D P b) :
    Fibre δ D P (fun i t => b i (a i t)) :=
  ⟨fun k _ w => y.forward k (x.forward k w),fun k _ w =>
    (x.back k (y.back k w)).eq (fun _ => (lower_compose (hp _) (x.ok _) (y.ok _)).symm),
    fun _ => (x.ok _).cat (y.ok _)⟩

def Fibre.minimum (hp : ∀ i, 0 < P i) (x : Fibre δ D P a) (y : Fibre δ D P b) :
    Fibre δ D P (fun i t => min (a i t) (b i t)) := by
  refine ⟨?_,?_,fun _ => (x.ok _).min (y.ok _)⟩
  · intro J E e k w v
    apply v.bind (Nat.le_refl _)
    intro z
    have r := k.comp (Access.plus E (fun j => Cell.num (w j)))
    exact (x.forward r z).min (y.forward r z)
  · intro J E e k w v
    apply v.bind (Nat.le_refl _)
    intro z
    have r := k.comp (Access.plus E (fun j => Cell.num (w j)))
    exact ((x.back r z).max (y.back r z)).eq (fun _ =>
      (lower_minimum (hp _) (x.ok _) (y.ok _)).symm)

end

/-- A pair of maps with lookup in both directions at the same cost. -/
structure Bidirectional (δ : Nat) (D : Context I) (P : I → Int) (f : I → Change (Int → Int)) where
  old : Fibre δ D P (fun i => (f i).src)
  new : Fibre δ D P (fun i => (f i).dst)

def Bidirectional.first (v : Bidirectional δ D P f) :
    Query δ D (fun i => (f i).src) := v.old.forward

def Bidirectional.last (v : Bidirectional δ D P f) :
    Query δ D (fun i => (f i).dst) := v.new.forward

def Bidirectional.atCtx (v : Bidirectional δ D P f) (k : Access E D j) :
    Bidirectional δ E (fun i => P (j i)) (fun i => f (j i)) :=
  ⟨v.old.atCtx k,v.new.atCtx k⟩

/-- Sending a batch may repeat values already supplied in the previous step. -/
structure Supply (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (a b : I → Parcel) (p : I → Nat) where
  good : ∀ i, Parcel.Covers (P i) (a i) (b i) (p i)
  send : Budget D m (fun i => (a i).cash (b i) (p i)) →
    Σ' z : I → Keys, Batch δ D m z ×'
      (∀ i x, x ∈ (b i).keys → x ∉ (a i).keys → x ∈ z i) ∧
      ∀ i x, x ∈ z i → x ∈ (b i).keys

def Supply.up (h : Supply δ D m P a b p) (e : ∀ i, p i ≤ q i) :
    Supply δ D m P a b q :=
  ⟨fun _ => (h.good _).up (e _),fun u => h.send (u.smaller fun i =>
    Nat.sub_le_sub_right (Nat.add_le_add_left (e i) _) _)⟩

def Supply.mix (h : Supply δ D m P a b p) (v : Supply δ D m P c d q) :
    Supply δ D m P (fun i => (a i).mix (c i)) (fun i => (b i).mix (d i))
      (fun i => p i + q i) := by
  refine ⟨fun _ => (h.good _).mix (v.good _),?_⟩
  intro cost
  have e (i : I) := (h.good i).join (v.good i)
  obtain ⟨s,r,in1,out1⟩ := h.send (cost.smaller fun i => by rw [e]; omega)
  obtain ⟨t,z,in2,out2⟩ := v.send (cost.smaller fun i => by rw [e]; omega)
  refine ⟨_,r.union z,?_,?_⟩
  · intro i x
    simp only [Parcel.mix,mem_union]
    specialize in1 i x; specialize in2 i x; grind
  · intro i x a
    exact (mem_union ..).mpr (((mem_union ..).mp a).imp (out1 i _) (out2 i _))

def Supply.deposit (h : Supply δ D m P a b p)
    (cost : Budget D m (fun i => (a i).cash (b i) (p i)))
    (old : SetRead δ D r) (prev : ∀ i, Parcel.Ready (P i) (a i) (r i)) :
    Batch δ D m (fun i => ((r i).union (b i).keys).diff (r i)) := by
  obtain ⟨z,w,h₁,h₂⟩ := h.send cost
  apply (w.diff old).eq
  intro i
  ext x
  simp only [mem_diff,mem_union]
  specialize h₁ i x; specialize h₂ i x
  have := (prev i).2 x
  grind

def Register.kept (z : Register δ D m P s) :
    Supply δ D m P (fun i => bank (s i).src) (fun i => bank (s i).dst) (fun _ => 0) :=
  ⟨fun i => Parcel.kept (z.grows i),fun _ =>
    ⟨_,z.added,fun _ _ a b => (mem_diff ..).mpr ⟨a,b⟩,
      fun _ _ e => ((mem_diff ..).mp e).1⟩⟩

def Batch.present (w : Batch δ D m k) (u : ∀ i, Inside (P i) (r i))
    (v : ∀ i, Inside (P i) (k i)) :
    Supply δ D m P (fun i => loose (r i)) (fun i => loose (k i))
      (fun i => (k i).size) :=
  ⟨fun _ => donate (u _) (v _),fun _ => ⟨_,w,fun _ _ a _ => a,fun _ _ a => a⟩⟩

def Register.dirty (z : Register δ D m P s) (per : Period δ D P) (w : Bidirectional δ D P f)
    (d : Batch δ D m k) (u : ∀ i, (s i).Partial (P i) (f i) (k i))
    (cost : Budget D m (fun i => (s i).price (P i) (f i) (k i))) :
    Batch δ D m (fun i => Two.dirty (P i) (k i) (s i).src (s i).dst (f i).src (f i).dst) :=
  Batch.dirty per z.right (fun _ => (z.grows _).2.1) (fun _ => (u _).safe)
    (fun _ => (u _).start) (fun _ => (u _).stop) w.old w.new d z.added
    (cost.smaller fun i => ((u i).price (per.pos i)).1)

def Register.gain (z : Register δ D m P s) (per : Period δ D P) (w : Bidirectional δ D P f)
    (d : Batch δ D m k) (u : ∀ i, (s i).Partial (P i) (f i) (k i))
    (cost : Budget D m (fun i => (s i).price (P i) (f i) (k i))) :
    Batch δ D m (fun i => Two.gain (P i) (s i).src (s i).dst (f i).src (f i).dst) :=
  Batch.gain per z.left z.right (fun _ => (z.grows _).1) (fun _ => (z.grows _).2.1)
    (fun _ => (u _).start) (fun _ => (u _).stop) (fun _ => (z.grows _).2.2)
    (fun _ => (u _).edits) w.old w.new (z.dirty per w d u cost)

def Register.sample (z : Register δ D m P s) (per : Period δ D P) (w : Bidirectional δ D P f)
    (d : Batch δ D m k) (u : ∀ i, (s i).Partial (P i) (f i) (k i))
    (cost : Budget D m (fun i => (s i).price (P i) (f i) (k i)))
    (old : Fast δ D (fun i => Two.sheet (P i) (s i).src (f i).src)) :
    Work δ D m (fun i => Two.sheet (P i) (s i).dst (f i).dst) :=
  sheetRepair per z.right (fun _ => (z.grows _).1) (fun _ => (z.grows _).2.1)
    (fun _ => (z.grows _).2.2) (fun _ => (u _).edits) old w.old w.new (z.dirty per w d u cost)

def Register.sent (z : Register δ D m P s) (per : Period δ D P) (w : Bidirectional δ D P f)
    (d : Batch δ D m k) (u : ∀ i, (s i).Partial (P i) (f i) (k i)) :
    Supply δ D m P (fun i => image (P i) (f i).src (s i).src)
      (fun i => image (P i) (f i).dst (s i).dst) (fun i => 5*(k i).size) :=
  ⟨fun i => Parcel.sent (per.pos i) (u i),fun g =>
    ⟨_,z.gain per w d u g,fun _ _ a b => (mem_diff ..).mpr ⟨a,b⟩,
      fun _ _ e => ((mem_diff ..).mp e).1⟩⟩

end Two.Machine
