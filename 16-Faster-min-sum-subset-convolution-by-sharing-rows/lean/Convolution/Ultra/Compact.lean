module

public import Convolution.Ultra.Credit

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The exact equations are evaluated on the original tables. The
selector and successful filtering passes see only residues and masks. -/

namespace MSSC.Ultra

open Heavy Wide

structure Source {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (r : I → Rows) where
  data : Fast n x (fun i => (q i).data)
  get : Fast n x r
  poly : Poly n (dim q)
  wide : Credit n (dim q) (width q)
  ready : Ready q r

abbrev quick {I : Type} (q : I → Digit) := fun i => 2^(q i).n*(q i).w

variable {I A B J : Type} [Model A] [Model B] {x : I → A} {n : I → Nat}
    {q : I → Digit} {r : I → Rows} {f : I → Table} {a : I → Item} {e : I → Eqn}

theorem valid_small (p : Poly n (dim q)) (he : ∀ i, valid (q i).n (e i)) : Small n e := by
  have h := fun i => Classical.choose_spec (he i)
  exact (item_small _ p (fun i => (h i).1) (fun i => (h i).2.1)).pair
    ((item_small _ p (fun i => (h i).1) (fun i => (h i).2.2.1)).pair
      (Small.int ((Small.const 1).le fun i => (h i).2.2.2)))

namespace Source

def attach (h : Source n x q r) (y : I → B) : Source n (fun i => (x i,y i)) q r :=
  ⟨h.data.attach y,h.get.attach y,h.poly,h.wide,h.ready⟩

def pull (h : Source n x q r) (p : J → I) :
    Source (fun j => n (p j)) (fun j => x (p j)) (fun j => q (p j)) (fun j => r (p j)) :=
  ⟨h.data.pull p,h.get.pull p,h.poly.reindex p,h.wide.reindex p,
   ⟨fun _ => h.ready.full _,fun _ => h.ready.count _⟩⟩

def member (h : Source n x q r) (l : I → List B) :
    Source (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => q p.1) (fun p => r p.1) :=
  (h.pull Sigma.fst).attach _

def dimension (h : Source n x q r) : Param n x (dim q) := ⟨h.data.fst,h.poly⟩

theorem pos (h : Source n x q r) (i) : 0 < (q i).w :=
  h.wide.pos i

theorem once (_h : Source n x q r) : Within n (width q) (quick q) :=
  .by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

def value (h : Source n x q r) (ha : Known n x a) :
    Long n (width q) x (fun i => (q i).val (a i)) := by
  have z := h.data.snd.snd
  have u := Long.read (z.fst.get ha.fst) (fun i => bound_digit ((q i).left _))
    (.refl n (width q))
  have v := Long.read (z.snd.get ha.snd.fst) (fun i => bound_digit ((q i).right _))
    (.refl n (width q))
  exact (u.add v).add ((Long.short ha.snd.snd (width q)).shl (h.data.snd.fst.work _) (.refl _ _))

def reduce (h : Source n x q r) (hf : Fast n x f)
    (bound : ∀ i a, 0 ≤ f i a ∧ f i a < (2:Int)^(q i).w) :
    Work n x (fun i => red (q i).n (f i) 3) (quick q) := by
  have a := (hf.member (masks q)).get ((ShortRows.cube h.poly).arg _)
  apply Long.fill h.dimension h.pos (.refl _ _)
  exact (Long.read a (fun _ => bound_digit (bound ..)) (.refl _ _)).mod (.int _ 3)

def prepare (h : Source n x q r) : Work n x (Ready.X q r) (quick q) := by
  have u := h.data.snd.snd
  have a := h.reduce u.fst fun i => (q i).left
  have b := h.reduce u.snd fun i => (q i).right
  have v := Long.radix (h.data.snd.fst.work _) (.refl n (width q))
  have c := (v.mod (.int _ 3)).code.budget h.once
  exact (h.data.fst.work _).both ((h.get.work _).both (a.both (b.both c)))

def compact (h : Source n x q r) {v : I → B} (g : Work n (Ready.X q r) v (width q)) :
    Work n x v (quick q) :=
  h.prepare.thenDo (g.budget h.once)

def equations (h : Source n x q r) :
    Work n x (fun i => chosen (q i) (r i)) (quick q) := by
  refine h.compact (Pivot.pay Instance.pick h.ready.job ?_)
  intro i
  obtain ⟨e,a,b⟩ := h.wide.cost i
  exact ⟨e,a.pick,b⟩

def predictions (h : Source n x q r) :
    Work n x (fun i => gaps (q i) (r i)) (quick q) := by
  refine h.compact (Pivot.pay Instance.predict h.ready.job ?_)
  intro i
  obtain ⟨e,a,b⟩ := h.wide.cost i
  exact ⟨e,a.predict,b⟩

def advances (h : Source n x q r) (ht : ∀ i, exactRows (q i) (r i)) :
    Work n x (fun i => (q i).next (r i)) (quick q) := by
  refine h.compact (Pivot.pay Instance.survivors (h.ready.yes ht) ?_)
  intro i
  obtain ⟨e,a,b⟩ := h.wide.cost i
  exact ⟨e,a.survivors,b⟩

def evaluate (h : Source n x q r) (he : Known n x e) :
    Work n x (fun i => decide ((q i).val (e i).1 - (q i).val (e i).2.1 = (e i).2.2))
      (width q) :=
  ((h.value he.fst).sub (h.value he.snd.fst)).eq (.short he.snd.snd _)

theorem short (h : Source n x q r) : ShortRows n (fun i => chosen (q i) (r i)) :=
  valid_small (h.poly.reindex Sigma.fst) (fun p => chosen_ok (h.ready.full _) p.2.property)

end Source
end MSSC.Ultra
