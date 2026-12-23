module

public import Convolution.Chunks.Access

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A window carries the code for accessing a saved position, the
correctness invariant there, and a polynomial bound on its width. -/

namespace MSSC.Chunks
open Wide

structure Window {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (p : I → Input) (i w : I → Nat) (r : I → Data) where
  base : Base n x p
  index : Known n x i
  start : ∀ z, i z ≤ (p z).b+1
  wid : Param n x w
  data : Fast n x r
  count : Poly n (fun z => (r z).tags.length)
  valid : ∀ z, Valid (p z) (i z) (r z)
  size : ∀ z, Narrow (p z) (i z) (r z) (w z)

variable {A B I J : Type} [Model A] [Model B] {n i j k w d : I → Nat} {x : I → A}
    {p : I → Input} {r : I → Data} {v f : I → Table}

def Base.emptyWindow (h : Base n x p) :
    Window n x p (fun _ => 0) (fun _ => 0) (fun _ => empty) :=
  ⟨h,.nat _ 0,fun _ => Nat.zero_le _,.const _ 0,
    (Fast.zeroTable _).pair ((Fast.zeroTable _).pair ((Fast.zeroTable _).pair
      ((Fast.lit _ 0).cons (Fast.nil _ Int)))),.const _,fun _ => empty_valid _,fun _ => zero_narrow _⟩

namespace Window

def pull (h : Window n x p i w r) (a : J → I) :
    Window (fun z => n (a z)) (fun z => x (a z)) (fun z => p (a z))
      (fun z => i (a z)) (fun z => w (a z)) (fun z => r (a z)) :=
  ⟨h.base.pull a,h.index.pull a,fun _ => h.start _,h.wid.pull a,h.data.pull a,
    h.count.reindex a,fun _ => h.valid _,fun _ => h.size _⟩

def attach (h : Window n x p i w r) (a : I → B) :
    Window n (fun z => (x z,a z)) p i w r :=
  ⟨h.base.attach a,h.index.attach a,h.start,h.wid.attach a,h.data.attach a,
    h.count,h.valid,h.size⟩

def offset (h : Window n x p i w r) (hv : Fast n x v)
    (bf : ∀ z s, (f z s).natAbs ≤ 2^((p z).b+2))
    (bv : ∀ z, ∀ s ∈ cube (p z).n, (f z s - v z s).natAbs ≤ 2^w z) :
    Line n x p v := by
  have hw := ((Wide.Source.bound n p 2).add (h.wid.poly.within _)).add ((Poly.const 1).within _)
  apply h.base.line hv hw
  intro z s hs
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ((p z).b+2) (w z))
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left (w z) ((p z).b+2))
  have := bv z s hs
  have := bf z s
  rw [Nat.pow_succ]
  omega

def first (h : Window n x p i w r) : Line n x p (fun z => (r z).a) :=
  h.offset (f:=fun z => (p z).leftAt (i z)) h.data.fst
    (fun z s => Nat.le_trans (prefix_bound (p z).smallF _ _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (fun z s hs => ((h.size z).1 s hs).1)

def second (h : Window n x p i w r) : Line n x p (fun z => (r z).b) :=
  h.offset (f:=fun z => (p z).rightAt (i z)) h.data.snd.fst
    (fun z s => Nat.le_trans (prefix_bound (p z).smallG _ _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (fun z s hs => ((h.size z).1 s hs).2.1)

def third (h : Window n x p i w r) : Line n x p (fun z => (r z).c) :=
  h.offset (f:=fun z => (p z).state (i z)) h.data.snd.snd.fst
    (fun z => Input.state_bound _ _ (h.start z)) (fun z s hs => ((h.size z).1 s hs).2.2)

def tags (h : Window n x p i w r) (hd : Known n x d) (he : Within n d (width p)) :
    Work n x (fun z => (r z).tags.map fun t => t * (2:Int)^d z) (unitCost p) := by
  let l z := (r z).tags
  have hw : Within n (width p) (unitCost p) :=
    h.base.shelf.pay.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have ht : Small (fun z : AtList l => n z.1) (fun z => z.2.val) :=
    Small.int ((Small.pow2 (h.wid.poly.reindex Sigma.fst)).le
      fun z => (h.size z.1).2 _ z.2.property)
  have u := Long.short ((Fast.id (n:=fun z => n z.1) (fun z : AtList l => (x z.1,z.2.val))).snd.see ht) (fun z => width p z.1)
  have a := u.up (hd.member l) (he.reindex Sigma.fst)
  exact ((h.data.snd.snd.snd.work _).collect (f:=fun z t => t*(2:Int)^d z)
    (w:=fun z _ => width p z) a.code (poly_bill h.count _)).budget hw

def load (h : Window n x p i w r) (hj : Known n x j) (hd : Known n x d)
    (he : Within n d (width p)) (hf : Line n x p f) :
    Work n x (fun z => Chunks.load (p z) (r z) (j z) (d z) (f z)) (unitCost p) := by
  let l z := cube (p z).n
  have q := hd.member l
  have u := he.reindex (@Sigma.fst I (fun z => {s // s ∈ cube (p z).n}))
  have a := (h.base.left hj).sub (h.first.up q u)
  have b := (h.base.right hj).sub (h.second.up q u)
  have c := hf.sub (h.third.up q u)
  exact (h.base.fill a).both ((h.base.fill b).both ((h.base.fill c).both (h.tags hd he)))

end Window
end MSSC.Chunks
