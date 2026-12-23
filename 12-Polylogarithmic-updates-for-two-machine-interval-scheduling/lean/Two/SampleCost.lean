module

public import Two.Repair

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell Keys

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {p w a b : I → Int} {s t : I → Keys} {f g : I → Int → Int}

structure Period (δ : Nat) (D : Context I) (p : I → Int) where
  read : Word δ D p
  pos : ∀ i, 0 < p i

def Period.atCtx (h : Period δ D p) (u : Access E D e) :
    Period δ E (fun j => p (e j)) :=
  ⟨h.read.atCtx u,fun _ => h.pos _⟩

def Period.raiseTo (h : Period δ D p) (j : Nat) (le : δ ≤ j := by decide) :
    Period j D p := ⟨h.read.raiseTo j le,h.pos⟩

def Period.next (h : Period δ D p) : Period (δ+1) D p := ⟨h.read.next,h.pos⟩

theorem Period.short (h : Period δ D p) (lo : ∀ i, 0 ≤ a i) (hi : ∀ i, a i < p i) :
    Short D a := (Short.int D 0).inside h.read.small lo (fun _ => Int.le_of_lt (hi _))

def Batch.transmit (u : Batch δ D m s) (h : Period δ D p) (q : Query δ D f) :
    Batch δ D m (fun i => Keys.transmit (p i) (f i) (s i)) :=
  u.image _ (fun e _ x => (q e x).mod (h.read.atCtx e))

def Batch.outputs (h : Period δ D p) (u : SetRead δ D s)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i))
    (q : Query δ D f) (inv : Query δ D (fun i => lower (p i) (f i)))
    (l : Word δ D a) (r : Word δ D b) (len : ∀ i, b i-p i < a i) :
    Batch δ D (fun i => (Two.outputs (p i) (s i) (a i) (b i) (f i)).size+1)
      (fun i => Two.outputs (p i) (s i) (a i) (b i) (f i)) := by
  have low := Query.direct q l
  have hi := (low.sub (Word.int _ 1)).max (Query.direct q r)
  have good := fun i => outputs_span (h.pos i) (hs i) (len i) (c i)
  apply Batch.bounded low.small hi.small good
  apply enumerate low hi good
  intro J E e k x wx _
  have z := inv k wx
  have y := (Stored.atCtx u k).ceil (h.read.atCtx k) ((l.atCtx k).max z)
  refine ((y.le (r.atCtx k)).word (q k y) ((hi.atCtx k).add (Word.int _ 1))).eq ?_
  intro j
  exact (outputs_next (h.pos _) (hs _) (len _) (c _) _).symm

def Batch.affected (h : Period δ D p) (u : SetRead δ D t)
    (ht : ∀ i, Inside (p i) (t i)) (cf : ∀ i, Circle (p i) (f i))
    (cg : ∀ i, Circle (p i) (g i)) (r : Query δ D (fun i => lower (p i) (f i)))
    (q' : Query δ D g) (r' : Query δ D (fun i => lower (p i) (g i))) (ww : Word δ D w)
    (a : Batch δ D m (fun i => (t i).diff (s i)))
    (cost : Budget D m (fun i => (newly (p i) (w i) (t i) (f i) (g i)).size + 1)) :
    Batch δ D m (fun i => Two.affected (p i) (w i) (s i) (t i) (f i) (g i)) := by
  have first := r (Access.refl _) ww
  have last : Word δ D (fun i => adj (p i) (f i) (w i)) :=
    ((r (Access.refl _) (ww.add (Word.int _ 1))).sub (Word.int _ 1)).eq
      (by intro i; simp [lower])
  have mid := (Batch.outputs h u ht cg q' r' first last (fun i => lower_len
    (h.pos i) (cf i) _)).adjust cost
  exact (mid.image _ (fun k _ x => x.mod (h.read.atCtx k))).union
    ((a.transmit h q').union ((Batch.one (ww.mod h.read)).adjust (.le a.pos)))

def preWord (h : Period δ D p) (u : SetRead (δ+1) D s) (c : ∀ i, Circle (p i) (f i))
    (q : Query δ D f) (wa : Word (δ+1) D a) :
    Word (δ+1) D (fun i => pre (p i) (s i) (f i) (a i)) :=
  Stored.ceil u h.read.next (Query.direct (q.lower h.read h.pos c) wa)

def preEntryDirect (h : Period δ D p) (u : SetRead δ D s)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i))
    (q : Query δ D f) (inv : Query δ D (fun i => lower (p i) (f i))) (wa : Word δ D a) :
    Fast δ D (fun i => (transmit (p i) (f i) (s i)).entries
      (fun y => num (pre (p i) (s i) (f i) y)) (a i)) := by
  have z := Stored.ceil u h.read (inv (Access.refl D) wa)
  apply Fast.freeze z.read
  intro E e stored
  have z : Word δ E (fun i => pre (p i) (s i) (f i) (a i)) :=
    ⟨stored.raiseTo _ (Nat.zero_le _),z.small.atCtx e⟩
  have h := h.atCtx e
  have u := Stored.atCtx u e
  have wa := wa.atCtx e
  have q : Query δ E f := fun k => q (e.comp k)
  have ok := (((Word.int E 0).le wa).and (wa.lt h.read)).and
    (((Stored.member u (z.mod h.read)).and ((Query.direct q z).test wa)))
  have test := ok.iff (q:=fun i => a i ∈ transmit (p i) (f i) (s i)) (by
    intro i
    constructor
    · rintro ⟨b,t⟩
      exact (pre_member (h.pos _) (hs _) (c _) b.1 b.2).mpr t
    · intro m
      have hb := transmit_inside (h.pos _) _ _ _ m
      exact ⟨hb,(pre_member (h.pos _) (hs _) (c _) hb.1 hb.2).mp m⟩)
  exact test.ite (z.read.both (Fast.nil E)) (Fast.nil E)

def preEntry (h : Period δ D p) (u : SetRead (δ+1) D s)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i))
    (q : Query δ D f) (wa : Word (δ+1) D a) :
    Fast (δ+1) D (fun i => (transmit (p i) (f i) (s i)).entries
      (fun y => num (pre (p i) (s i) (f i) y)) (a i)) :=
  preEntryDirect h.next u hs c q.next (q.lower h.read h.pos c) wa

/-- For the adjoint of a monotone periodic function, the first
argument attaining at least y is just f y. -/
theorem lower_inverse {P y : Int} {F : Int → Int} (hp : 0 < P) (c : Circle P F) :
    lower P (adj P F) y = F y :=
  Int.le_antisymm
    ((lower_le hp (c.adjoint hp) ..).mpr ((adj_le hp c ..).mpr (Int.le_refl _)))
    ((adj_le hp c ..).mp (lower_at hp (c.adjoint hp) y))

/-- The only search is for the output of the adjoint. Its inverse
lookup in the body uses a direct query of the original function. -/
def sampleBirth (h : Period δ D p) (u : SetRead (δ+1) D s)
    (c : ∀ i, Circle (p i) (f i)) (q : Query δ D f) (a : Batch (δ+1) D m s) :
    Work (δ+1) D m (fun i => sample (p i) (s i) (adj (p i) (f i))) := by
  have inv : Query (δ+1) D (fun i => adj (p i) (f i)) := q.adjoint h.read h.pos c
  apply (a.transmit h.next inv).build
    (v:=fun i y => num (pre (p i) (s i) (adj (p i) (f i)) y))
  intro J E e k y _ wy
  exact ((Stored.ceil (Stored.atCtx u k) (h.read.next.atCtx k) (q.next k wy)).read).eq
    (by intro j; rw [pre,lower_inverse (h.pos _) (c _) ])

def sampleUpdate (h : Period δ D p) (v : SetRead δ D t)
    (hs : ∀ i, Inside (p i) (s i)) (ht : ∀ i, Inside (p i) (t i))
    (cf : ∀ i, Circle (p i) (f i)) (cg : ∀ i, Circle (p i) (g i))
    (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (d : ∀ i, Local (p i) (w i) (f i) (g i))
    (old : Fast δ D (fun i => sample (p i) (s i) (f i))) (q' : Query δ D g)
    (inv : Query δ D (fun i => lower (p i) (g i)))
    (a : Batch δ D m (fun i => affected (p i) (w i) (s i) (t i) (f i) (g i))) :
    Work δ D m (fun i => sample (p i) (t i) (g i)) := by
  let entries' := fun (i : I) (k : Keys) (u : Int → Int) =>
    (transmit (p i) u k).entries (fun y => num (pre (p i) k u y))
  apply a.patchWork (old:=fun i => entries' i (s i) (f i))
    (new:=fun i => entries' i (t i) (g i)) (old.weaken a.pos)
  · intro i x e
    exact sample_stable (h.pos i) (hs i) (ht i) (cf i) (cg i) (d i) (sub i) e
  · intro J E e k y _ wy
    exact preEntryDirect (h.atCtx k) (Stored.atCtx v k) (fun _ => ht _) (fun _ => cg _)
      (q'.atCtx k) (fun v => inv (k.comp v)) wy

def sampleValue (h : Period δ D p)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i))
    (old : Fast δ D (fun i => sample (p i) (s i) (f i)))
    (bound : Short D (fun i => f i 0))
    (wa : Word δ D a) (ha : ∀ i, repeats (p i) (transmit (p i) (f i) (s i)) (a i)) :
    Word δ D (fun i => pre (p i) (s i) (f i) (a i)) := by
  have store : Stored δ D (fun i => transmit (p i) (f i) (s i))
      (fun i y => num (pre (p i) (s i) (f i) y)) := old
  have x := wa.mod h.read
  have val := store.value x ha
  have sh : Short D (fun i => pre (p i) (s i) (f i) (a i % p i)) := by
    have m := x.small.sub bound
    apply (m.sub h.read.small).inside (m.add h.read.small)
    all_goals
      intro i
      have mem := (ha i)
      have ey : repeats (p i) (transmit (p i) (f i) (s i)) (a i % p i) := by
        unfold repeats; rw [Int.emod_emod]; exact mem
      have e := (pre_spec (h.pos _) (hs _) (c _) ey).2
      have z := (c i).range (h.pos i) (pre (p i) (s i) (f i) (a i % p i))
      omega
  have word : Word δ D (fun i => pre (p i) (s i) (f i) (a i % p i)) := ⟨val,sh⟩
  refine (word.add (wa.sub x)).eq ?_
  intro i
  have hd := div_diff.mpr (Int.emod_emod (a i) (p i)).symm
  have ey : repeats (p i) (transmit (p i) (f i) (s i)) (a i % p i) := by
    unfold repeats; rw [Int.emod_emod]; exact ha i
  have z := pre_shift (h.pos i) (hs i) (c i) ey hd
  rw [show a i % p i + (a i - a i % p i) = a i by omega] at z
  exact z.symm

def sampleRead {base : I → Int → Int} (h : Period δ D p)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i))
    (old : Fast δ D (fun i => sample (p i) (s i) (f i)))
    (bound : Short D (fun i => f i 0)) (wa : Word δ D a)
    (wb : Word δ D (fun i => base i (a i))) :
    Word δ D (fun i => overlay (p i) (base i) (s i) (f i) (a i)) := by
  have store : Stored δ D (fun i => transmit (p i) (f i) (s i))
      (fun i y => num (pre (p i) (s i) (f i) y)) := old
  have z := store.ceil h.read wa
  apply z.bind (Nat.le_refl _)
  intro z
  have e := Access.plus D (fun i => num ((transmit (p i) (f i) (s i)).ceil (p i) (a i)))
  have h := h.atCtx e
  have wa := wa.atCtx e
  have wb := wb.atCtx e
  have bound := bound.atCtx e
  have old := old.atCtx e
  apply (z.lt (wa.add h.read)).casesWord
  · intro J E e k yes
    have v := sampleValue (h.atCtx k) (fun _ => hs _) (fun _ => c _)
      (old.atCtx k) (bound.atCtx k) (z.atCtx k)
      (fun j => (ceil_spec (h.pos _) _ _).hit (yes j))
    exact ((wb.atCtx k).min v).eq (fun j => (ite_eq_left (yes j)).symm)
  · intro J E e k no
    exact (wb.atCtx k).eq (fun j => (ite_eq_right (no j)).symm)

end Two.Machine
