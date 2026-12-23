module

public import RangeLIS.WordProof

@[expose] public section

/-!
Radix rows for a persistent map of pairs of integers.
-/

/-!
A two-key radix tree. Alternate low digits of the two keys. An internal
node owns a row of child addresses in bank b. Disjoint address sets
justify updating a single cell of a row in place.
-/

namespace RangeLIS.CPU

def Extends (h k : Pool) :=
  h.size ≤ k.size ∧ ∀ i, i ≤ h.size → k.read i = h.read i

theorem Extends.trans {h k b : Pool} (m : Extends h k) (n : Extends k b) : Extends h b :=
  ⟨Nat.le_trans m.1 n.1,fun i hi => (n.2 i (Nat.le_trans hi m.1)).trans (m.2 i hi)⟩

theorem Pool.grow (h : Pool) (x y : Nat) : Extends h (h.push x y) := by
  refine ⟨Nat.le_succ _,fun i hi => ?_⟩
  simp [read,push,hi,show i ≤ h.size+1 by omega,show i ≠ h.size+1 by omega]

@[simp] theorem Pool.latest (h : Pool) (x y : Nat) :
    (h.push x y).read (h.push x y).size = (x,y) := by simp [read,push]

abbrev Region := Nat → Prop
def emptyRegion : Region := fun _ => False

def Apart (U V : Region) := ∀ i, U i → V i → False
def Inside (U : Region) (n : Nat) := ∀ i, U i → i ≤ n
def IncludeNew (U : Region) (a b : Nat) : Region := fun i => U i ∨ a < i ∧ i ≤ b

structure Split (U : Region) (p : Nat) (S : Nat → Region) : Prop where
  inside : ∀ i t, S i t → U t
  away : ∀ i, ¬S i p
  apart : ∀ i j, i ≠ j → Apart (S i) (S j)

def Tree (h : Board) : Nat → Nat → Region → Prop
  | 0, p, _ => p ≤ h.size
  | d+1, p, U =>
    p ≤ h.size ∧ (0 < p → U p) ∧ ∃ S, Split U p S ∧
      ∀ i < h.base, Tree h d (h.fetch p i) (S i)

def FitsDigits (B : Nat) : Nat → Nat → Nat → Prop
  | 0, x, y => x = 0 ∧ y = 0
  | d+1, x, y => FitsDigits B d y (x/B)

def observe (h : Board) : Nat → Nat → Nat → Nat → Nat
  | 0, p, _, _ => (h.toPool.read p).1
  | d+1, p, x, y => observe h d (h.fetch p (x%h.base)) y (x/h.base)

def install (h : Board) (p i u : Nat) : Board × Nat :=
  if p = 0 then ((h.add 0 0).write (h.size+1) i u,h.size+1) else (h.write p i u,p)

def insert (h : Board) : Nat → Nat → Nat → Nat → Nat → Board × Nat
  | 0, _, _, _, z => (h.add z 0,h.size+1)
  | d+1, p, x, y, z =>
    let c := insert h d (h.fetch p (x%h.base)) y (x/h.base) z
    install c.1 p (x%h.base) c.2

def Fresh (h : Board) := ∀ p, h.size < p → ∀ i, h.pages.data p i = 0

structure Edit (h k : Board) (U : Region) : Prop where
  old : Extends h.toPool k.toPool
  base : k.base = h.base
  rounds : k.rounds = h.rounds
  stable : ∀ p, p ≤ h.size → ¬U p → ∀ j, k.fetch p j = h.fetch p j

variable {B d w p q i j x y z : Nat} {h k : Board} {U V : Region}

theorem complete (pos : 0 < B) (large : 2^w ≤ B^d) (a : x < 2^w) (b : y < 2^w) :
    FitsDigits B (2*d) x y := by
  have core : ∀ d x y, x < B^d → y < B^d → FitsDigits B (2*d) x y := by
    intro m
    induction m with
    | zero => intro x y xh yh; simp only [Nat.pow_zero] at *; exact ⟨by omega,by omega⟩
    | succ m ih =>
      intro x y xh yh
      rw [Nat.mul_succ]
      rw [Nat.pow_succ] at xh yh
      exact ih (x/B) (y/B) ((Nat.div_lt_iff_lt_mul pos).2 xh) ((Nat.div_lt_iff_lt_mul pos).2 yh)
  exact core _ _ _ (Nat.lt_of_lt_of_le a large) (Nat.lt_of_lt_of_le b large)

theorem Board.fetch_zero (h : Board) (i : Nat) : h.fetch 0 i = 0 := by simp [fetch]

theorem Tree.zero (h : Board) (d : Nat) (U : Region) : Tree h d 0 U := by
  induction d generalizing U with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    refine ⟨Nat.zero_le _,by omega,fun _ => emptyRegion,
      ⟨by intro _ _ a; contradiction,by intro i; exact id,by intro _ _ _ _ a; contradiction⟩,?_⟩
    intro i hi
    rw [Board.fetch_zero]
    exact ih _

theorem observe_zero (h : Board) (val : h.toPool.read 0 = (0,0)) (d x y : Nat) :
    observe h d 0 x y = 0 := by
  induction d generalizing x y with
  | zero => rw [observe,val]
  | succ d ih => rw [observe,Board.fetch_zero,ih]

theorem Apart.flip (a : Apart U V) : Apart V U := fun i b c => a i c b

theorem Tree.limit (a : Tree h d p U) : p ≤ h.size := by
  cases d
  · exact a
  · exact a.1

theorem Tree.up (a : Tree h d p U) (e : Edit h k V) (dis : Apart U V) :
    Tree k d p U ∧ ∀ x y, observe k d p x y = observe h d p x y := by
  induction d generalizing U p with
  | zero =>
    refine ⟨Nat.le_trans a.limit e.old.1,?_⟩
    intro x y
    rw [observe,observe,e.old.2 _ a.limit]
  | succ d ih =>
    obtain ⟨l,v,S,s,u⟩ := a
    have eq (i : Nat) : k.fetch p i = h.fetch p i := by
      by_cases z : p = 0
      · simp [z,Board.fetch_zero]
      exact e.stable p l (dis _ (v (by omega))) _
    have both (i : Nat) (hi : i < h.base) :=
      ih (u i hi) (fun t z => dis t (s.inside _ _ z))
    refine ⟨⟨Nat.le_trans l e.old.1,v,S,s,?_⟩,?_⟩
    · intro i hi
      rw [eq]
      exact (both i (by rwa [e.base] at hi)).1
    · intro x y
      rw [observe,observe,e.base,eq]
      by_cases hz : 0 < h.base
      · exact (both _ (Nat.mod_lt x hz)).2 _ _
      have ax := show h.base = 0 by omega
      have bx := e.base.trans ax
      have a0 : h.fetch p (x%h.base) = 0 := by simp [Board.fetch,ax]
      rw [a0]
      have z := ih (Tree.zero h d emptyRegion) (fun _ t => False.elim t)
      exact z.2 _ _

end RangeLIS.CPU

/-! Installing a child pointer changes no other row. -/

namespace RangeLIS.CPU

variable {p t i j x y z : Nat} {h k u : Board} {S T : Region}

theorem edit_add (h : Board) (x y : Nat) (U : Region) : Edit h (h.add x y) U := by
  refine ⟨h.toPool.grow x y,rfl,rfl,?_⟩
  intro q hq _ j
  simp [Board.fetch,Board.add,Pool.push,hq,show q ≤ h.size+1 by omega]

theorem Fresh.add (a : Fresh h) (x y : Nat) : Fresh (h.add x y) :=
  fun _ hr => a _ (Nat.le_trans (Nat.le_succ _) hr)

theorem Fresh.write (a : Fresh h) (p i z : Nat) : Fresh (h.write p i z) := by
  intro r hr j
  change h.size < r at hr
  simp only [Board.write]
  split
  · rename_i ok
    simp [Pages.set,show p ≠ r by omega,a r hr j]
  · exact a r hr j

theorem edit_write (h : Board) (p i z : Nat) : Edit h (h.write p i z) (fun r => p = r) := by
  refine ⟨⟨Nat.le_refl _,fun _ _ => rfl⟩,rfl,rfl,?_⟩
  intro q _ ne j
  simp only [Board.fetch,Board.write]
  by_cases eq : 0 < p ∧ p ≤ h.size ∧ i < h.base <;> simp [Pages.set,eq,ne]

theorem write_fetch (lo : 0 < p) (hi : p ≤ h.size) (small : i < h.base) (j z : Nat) :
    (h.write p i z).fetch p j = if i = j then z else h.fetch p j := by
  simp only [Board.write,lo,hi,small,and_self,ite_true,Board.fetch,Pages.set]
  by_cases eq : i = j
  · subst j; simp [small]
  · simp [eq]

theorem install_run (a : Fresh h) (hp : p ≤ h.size) (small : i < h.base) (z : Nat) :
    let pair := install h p i z
    let k := pair.1
    let q := pair.2
    Edit h k (fun r => p = r) ∧ Fresh k ∧ k.size ≤ h.size+1 ∧
    0 < q ∧ q ≤ k.size ∧ (q=p ∨ h.size < q) ∧
    ∀ j, k.fetch q j = if i = j then z else h.fetch p j := by
  by_cases e : p = 0
  · subst p
    rw [install,ite_eq_left (Eq.refl _)]
    let u := h.add 0 0
    have edit : Edit h (u.write (h.size+1) i z) (fun r => 0 = r) := by
      have v := edit_write u (h.size+1) i z
      have w := edit_add h 0 0 (fun r => 0 = r)
      refine ⟨w.old.trans v.old,rfl,rfl,?_⟩
      intro r hr ne j
      exact (v.stable r (Nat.le_trans hr w.old.1) (by omega) j).trans (w.stable _ hr ne _)
    refine ⟨edit,(a.add 0 0).write (h.size+1) i z,Nat.le_refl _,Nat.succ_pos _,Nat.le_refl _,.inr (Nat.lt_succ_self _),?_⟩
    intro j
    rw [write_fetch (Nat.succ_pos _) (Nat.le_refl _) (show i < u.base from small),Board.fetch_zero]
    simp [u,Board.fetch,Board.add,a _ (Nat.lt_succ_self _) j]
  · rw [install,ite_eq_right e]
    exact ⟨edit_write h p i z,a.write p i z,Nat.le_succ _,by omega,hp,.inl rfl,
      fun j => write_fetch (by omega) hp small j z⟩

def NewBranch (S : Nat → Region) (i a b : Nat) : Nat → Region :=
  fun j => if i=j then IncludeNew (S j) a b else S j

theorem Split.new (g : Split T p S') (cap : Inside T h.size)
    (hp : p ≤ h.size) (le : k.size ≤ u.size) (pq : t=p ∨ k.size<t)
    (old : h.size ≤ k.size) (i : Nat) :
    Split (IncludeNew T h.size u.size) t (NewBranch S' i h.size k.size) := by
  constructor
  · intro j r a
    unfold NewBranch at a
    split at a
    · rcases a with b|b
      · exact .inl (g.inside j r b)
      · exact .inr ⟨b.1,Nat.le_trans b.2 le⟩
    · exact .inl (g.inside j r a)
  · intro j a
    have ex : ¬ S' j t := by
      intro b
      have := cap t (g.inside _ _ b)
      exact g.away j (by rwa [show p = t by omega])
    unfold NewBranch at a
    split at a
    · rcases a with b|b
      · exact ex b
      · omega
    · exact ex a
  · intro j m ne r a b
    have bound (j : Nat) (h : S' j r) := cap r (g.inside j r h)
    unfold NewBranch at a b
    split at a <;> split at b
    · omega
    · rcases a with a|a
      · exact g.apart j m ne r a b
      · have := bound m b; omega
    · rcases b with b|b
      · exact g.apart j m ne r a b
      · have := bound j a; omega
    · exact g.apart j m ne r a b

end RangeLIS.CPU

/-! The replacement path mutates only nodes assigned to the chosen
region. Assign fresh internal rows along that path to the same region. -/

namespace RangeLIS.CPU

structure Written (h : Board) (d p x y z : Nat) (U : Region) (k : Board × Nat) : Prop where
  edits : Edit h k.1 U
  free : Fresh k.1
  bound : k.1.size ≤ h.size+(d+1)
  good : Tree k.1 d k.2 (IncludeNew U h.size k.1.size)
  read : ∀ a b, FitsDigits h.base d a b →
    observe k.1 d k.2 a b = if x = a ∧ y = b then z else observe h d p a b

variable {B d p x y z i a b : Nat} {h : Board} {U : Region}

theorem digit_align (same : x%B = a%B) : y=b ∧ x/B=a/B ↔ x=a ∧ y=b := by
  constructor
  · rintro ⟨rfl,eq⟩
    have e := Nat.mod_add_div x B
    rw [same,eq,Nat.mod_add_div] at e
    exact ⟨e.symm,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem written (old : Tree h d p U) (inside : Inside U h.size) (fresh : Fresh h)
    (pos : 0 < h.base) (key : FitsDigits h.base d x y) (z : Nat) :
    Written h d p x y z U (insert h d p x y z) := by
  induction d generalizing U p x y with
  | zero =>
    refine ⟨edit_add h z 0 U,fresh.add z 0,Nat.le_refl _,Nat.le_refl _,?_⟩
    intro a b fit
    rw [FitsDigits] at fit key
    simp only [insert,observe,Board.add,key.1,key.2,fit.1,fit.2,and_self,ite_true]
    exact congrArg Prod.fst (h.toPool.latest z 0)
  | succ d ih =>
    let i := x%h.base
    have small : i < h.base := Nat.mod_lt x pos
    obtain ⟨hp,has,S,split,sub⟩ := old
    have subcap : Inside (S i) h.size := fun t a => inside _ (split.inside _ _ a)
    let c := h.fetch p i
    let k := insert h d c y (x/h.base) z
    have w : Written h d c y (x/h.base) z (S i) k := ih (sub i small) subcap key
    let u := install k.1 p i k.2
    have le := w.edits.old.1
    have hp' := Nat.le_trans hp le
    have size : k.1.size ≤ h.size + (d+1) := w.bound
    obtain ⟨last,free,limit,lo,hi,atp,set⟩ :
        Edit k.1 u.1 (fun r => p = r) ∧ Fresh u.1 ∧ u.1.size ≤ k.1.size+1 ∧
        0 < u.2 ∧ u.2 ≤ u.1.size ∧ (u.2=p ∨ k.1.size<u.2) ∧
        ∀ j, u.1.fetch u.2 j = if i=j then k.2 else k.1.fetch p j :=
      install_run w.free hp' (by rw [w.edits.base]; exact small) k.2
    have adj : Edit h u.1 U := by
      refine ⟨w.edits.old.trans last.old,last.base.trans w.edits.base,
        last.rounds.trans w.edits.rounds,?_⟩
      intro q l ex j
      have mid := w.edits.stable q l (fun t => ex (split.inside _ _ t)) j
      by_cases eq : p=q
      · subst q
        have e : p = 0 := by have v : ¬0 < p := fun a => ex (has a); omega
        simp [e,Board.fetch_zero]
      exact (last.stable q (Nat.le_trans l le) eq j).trans mid
    have eq (j : Nat) : u.1.fetch u.2 j = if i=j then k.2 else h.fetch p j := by
      rw [set,w.edits.stable p hp (split.away i)]
    have ne (j : Nat) : Apart (S j) (fun r => p = r) := by
      rintro t v rfl
      exact split.away j v
    have disjoint : Apart (IncludeNew (S i) h.size k.1.size) (fun r => p = r) := by
      rintro t v rfl
      rcases v with v|v
      · exact split.away i v
      · omega
    have changed := w.good.up last disjoint
    have other (j : Nat) (l : j < h.base) (g : i ≠ j) :
        Tree u.1 d (h.fetch p j) (S j) ∧ ∀ a b,
        observe u.1 d (h.fetch p j) a b = observe h d (h.fetch p j) a b := by
      have e := (sub j l).up w.edits (split.apart j i (Ne.symm g))
      have r := e.1.up last (ne j)
      exact ⟨r.1,fun a b => (r.2 a b).trans (e.2 a b)⟩
    change Written h (d+1) p x y z U u
    refine ⟨adj,free,by omega,?_,?_⟩
    · refine ⟨hi,?_,NewBranch S i h.size k.1.size,split.new inside hp last.old.1 atp le i,?_⟩
      · intro _
        rcases atp with e|g
        · exact .inl (by rw [e]; exact has (by omega))
        · exact .inr ⟨Nat.lt_of_le_of_lt le g,hi⟩
      · intro j hj
        rw [adj.base] at hj
        rw [eq,NewBranch]
        split
        · subst j; exact changed.1
        · exact (other _ hj (by assumption)).1
    · intro a b fit
      have sa := Nat.mod_lt a pos
      rw [observe,observe,adj.base,eq]
      by_cases same : i = a%h.base
      · rw [ite_eq_left same,changed.2,w.read b (a/h.base) fit]
        simp only [digit_align same,c,same]
      · rw [ite_eq_right same,(other _ sa same).2,ite_eq_right]
        rintro ⟨rfl,_⟩
        exact same rfl

end RangeLIS.CPU

/-! Keep a key pair, counter, address and payload on the local stack.
Reads and writes use the same digit descent. -/

namespace RangeLIS.CPU
open Expr

def oddAt (i : Nat) := two .mod (slot i) (val 2)

def baseCode := one .base (val 0)
def digit (i : Nat) := two .mod (slot i) baseCode
def pick (i j : Nat) := two .fetch (slot j) (digit i)

def descend :=
  bind (slot 4) (bind (two .div (slot 3) baseCode) (bind (slot 5)
    (bind (pick 5 4) (bind (two .sub (slot 4) (val 1)) .again))))

def observeBody := test (slot 0) descend (one (.left .b) (slot 1))

def newLink :=
  let node := test (slot 2) (slot 2) (two (.alloc .b) (val 0) (val 0))
  bind node (bind (one .pin (digit 4)) (two .write (slot 1) (slot 2)))

def insertBody := test (slot 0) (bind descend newLink) (two (.alloc .b) (slot 4) (val 0))

variable {w i j d p x y z n t : Nat} {l : List Nat} {s u : State} {f q : Expr}
  {h : Board} {U : Region}

theorem odd_at (hp : 2 < 2^w) (a : l[i]?.getD 0 = x) (f : Expr) (s : State) :
    Pay w f (oddAt i) l s (x%2) s 3 :=
  ((Pay.slot i).out a).two (.val hp) .mod (show x%2 < 2^w by omega)

theorem base_read (w : Nat) (f : Expr) (s : State) (l : List Nat) :
    Pay w f baseCode l s s.b.base s 2 := Pay.zero.one .base

theorem digit_read (a : l[i]?.getD 0 = x) (fit : x < 2^w) (f : Expr) (s : State) :
    Pay w f (digit i) l s (x%s.b.base) s 4 :=
  ((Pay.slot i).out a).two (base_read ..) .mod (Nat.lt_of_le_of_lt (Nat.mod_le ..) fit)

def frame (l : List Nat) (d p x y z : Nat) := d::p::x::y::z::l

theorem down_step (hp : 2 < 2^w) (small : d+1 < 2^w) (hx : x < 2^w)
    (address : s.b.fetch p (x%s.b.base) < 2^w)
    (a : Pay w f f (frame (frame l (d+1) p x y z) d (s.b.fetch p (x%s.b.base)) y
      (x/s.b.base) z) s n u t) :
    Pay w f descend (frame l (d+1) p x y z) s n u (t+24) := by
  let l₀ := frame l (d+1) p x y z
  let l₁ := z::l₀
  let l₂ := (x/s.b.base)::l₁
  let l₃ := y::l₂
  let l₄ := s.b.fetch p (x%s.b.base)::l₃
  have k : Pay w f (two .div (slot 3) baseCode) l₁ s (x/s.b.base) s 4 :=
    (Pay.slot 3).two (base_read ..) .div (Nat.lt_of_le_of_lt (Nat.div_le_self x s.b.base) hx)
  have b : Pay w f (two .sub (slot 4) (val 1)) l₄ s d s 3 :=
    (Pay.slot 4).two (.val (by omega : 1 < 2^w)) .sub (show d < 2^w by omega)
  have c : Pay w f (pick 5 4) l₃ s (s.b.fetch p (x%s.b.base)) s 6 :=
    (Pay.slot 4).two (digit_read rfl hx f s) .fetch address
  exact ((Pay.slot (l := l₀) 4).bind (k.bind ((Pay.slot (l := l₂) 5).bind
    (c.bind (b.bind a.again))))).weaken (by omega)

def depthCost (d : Nat) := 56*(d+1)

theorem observe_run (hp : 2 < 2^w) (small : d < 2^w) (hx : x < 2^w) (hy : y < 2^w)
    (pos : 0 < s.b.base) (sz : s.b.size < 2^w) (old : Tree s.b d p U)
    (z : Nat) (l : List Nat) :
    Pay w observeBody observeBody (frame l d p x y z) s (observe s.b d p x y) s
      (depthCost d) := by
  induction d generalizing l p x y U with
  | zero =>
    exact Pay.weaken ((Pay.slot 0).no ((Pay.slot 1).one (.left .b))) (by unfold depthCost; omega)
  | succ d ih =>
    obtain ⟨_,_,S,_,sub⟩ := old
    have child := sub _ (Nat.mod_lt x pos)
    have h := ih (by omega) hy (Nat.lt_of_le_of_lt (Nat.div_le_self x s.b.base) hx) child
      (frame l (d+1) p x y z)
    have v := Pay.slot (l := frame l (d+1) p x y z) (w := w) (f := observeBody) (s := s) 0
    exact Pay.weaken (v.yes (Nat.succ_ne_zero d)
      (down_step hp small hx (Nat.lt_of_le_of_lt child.limit sz) h)) (by unfold depthCost; omega)

theorem allocate_branch (fit : x < 2^w) (sz : s.b.size+1 < 2^w)
    (hp : p ≤ s.b.size) (u y z d : Nat) (l : List Nat) (f : Expr) :
    let r := install s.b p (x%s.b.base) u
    Pay w f newLink (u::frame l (d+1) p x y z) s r.2 {s with b := r.1} 20 := by
  let l' := u::frame l (d+1) p x y z
  let entry := test (slot 2) (slot 2) (two (.alloc .b) (val 0) (val 0))
  have set (t : State) (v : Nat) (bound : v < 2^w) :
      Pay w f (bind (one .pin (digit 4)) (two .write (slot 1) (slot 2))) (v::l') t v
        {t with b := t.b.write v (x%t.b.base) u} 9 := by
    have a := (digit_read (l := v::l') (i := 4) rfl fit f t).one .pin
    exact a.bind ((Pay.slot 1).two (Pay.slot 2) .write bound)
  have go := Pay.slot (w := w) (s := s) (f := f) (l := l') 2
  unfold install
  by_cases e : p = 0
  · rw [ite_eq_left e]
    subst p
    have call : Pay w f entry l' s (s.b.size+1) {s with b := s.b.add 0 0} 5 :=
      go.no (Pay.zero.two Pay.zero (.alloc .b) sz)
    exact (call.bind (set _ _ sz)).weaken (by omega)
  · rw [ite_eq_right e]
    have call : Pay w f entry l' s p s 3 := go.yes e go
    exact (call.bind (set _ p (by omega))).weaken (by omega)

theorem insert_run (hp : 2 < 2^w) (small : d < 2^w) (hx : x < 2^w) (hy : y < 2^w)
    (old : Tree s.b d p U) (inside : Inside U s.b.size) (fresh : Fresh s.b) (pos : 0 < s.b.base)
    (key : FitsDigits s.b.base d x y) (space : s.b.size+(d+1) < 2^w) (z : Nat) (l : List Nat) :
    let k := insert s.b d p x y z
    Pay w insertBody insertBody (frame l d p x y z) s k.2 {s with b := k.1} (depthCost d) := by
  induction d generalizing l p x y U with
  | zero =>
    have v := Pay.slot (l := frame l 0 p x y z) (w := w) (s := s) (f := insertBody)
    exact Pay.weaken ((v 0).no ((v 4).two Pay.zero (.alloc .b) space)) (by unfold depthCost; omega)
  | succ d ih =>
    let m := x%s.b.base
    let c := s.b.fetch p m
    let k := insert s.b d c y (x/s.b.base) z
    obtain ⟨pb,_,S,split,sub⟩ := old
    have child := sub _ (Nat.mod_lt x pos)
    have mem : Inside (S m) s.b.size := fun j h => inside j (split.inside m j h)
    have a := ih (by omega) hy (Nat.lt_of_le_of_lt (Nat.div_le_self x s.b.base) hx) child mem key
      (by omega) (frame l (d+1) p x y z)
    have upd : Written s.b d c y (x/s.b.base) z (S m) k := written child mem fresh pos key z
    have bound := upd.bound
    have link := allocate_branch (s := {s with b := k.1}) hx (by change k.1.size+1 < _; omega)
      (Nat.le_trans pb upd.edits.old.1) k.2 y z d l insertBody
    change Pay _ _ _ _ _ (install k.1 p (x%k.1.base) k.2).2
      {s with b := (install k.1 p (x%k.1.base) k.2).1} _ at link
    rw [upd.edits.base] at link
    have v := Pay.slot (l := frame l (d+1) p x y z) (w := w) (s := s) (f := insertBody) 0
    have addr := Nat.lt_of_le_of_lt child.limit (by omega : s.b.size < 2^w)
    exact Pay.weaken (v.yes (Nat.succ_ne_zero d)
      ((down_step hp small hx addr a).bind link)) (by unfold depthCost; omega)

end RangeLIS.CPU
