module

public import Convolution.Compile

@[expose] public section
set_option autoImplicit false

/-! Derived rules for composing uniform programs without copying their intermediate tables. -/

namespace MSSC
variable {A B C D I J : Type} [Model A] [Model B] [Model C] [Model D] {n a b c t r : I → Nat} {x : I → A} {y : I → B} {z : I → C}

/-- Polynomial-time access to a value. The value can itself be a pointer. -/
def Fast (n : I → Nat) (x : I → A) (y : I → B) : Type := Work n x y (fun _ => 1)

/-- Polynomial-time access to a key of polynomial bit length. -/
structure Known [Sized B] (n : I → Nat) (x : I → A) (y : I → B) where
  fast : Fast n x y
  small : Small n y

def Work.weaken (h : Work n x y a) (le : ∀ i, a i ≤ b i) : Work n x y b :=
  h.budget (Within.by_le le)

def Work.change (h : Work n x y a) {y' : I → B} (e : ∀ i, y i = y' i) :
    Work n x y' a := funext e ▸ h

def Work.pull (h : Work n x y a) (p : J → I) :
    Work (fun j => n (p j)) (fun j => x (p j)) (fun j => y (p j)) (fun j => a (p j)) :=
  Work.restrict p h

def Work.fast (h : Work n x y b) (hb : Poly n b) : Fast n x y :=
  h.budget (hb.within _)

def Work.kpair (hy : Work n x y a) (hz : Work n x z b)
    (ha : Within n a c) (hb : Within n b c) :
    Work n x (fun i => (y i, z i)) c := (hy.pair hz).budget (ha.plus hb)

def Work.seq (hy : Work n x y a) (hz : Work n y z b)
    (ha : Within n a c) (hb : Within n b c) :
    Work n x z c := (hy.bind hz).budget (ha.plus hb)

def Work.keep (hy : Work n x y a) :
    Work n x (fun i => (x i, y i)) a :=
  (Work.id x).kpair hy ((Poly.const 1).within _) (.refl _ _)

def Work.thenDo (hy : Work n x y a) (hz : Work n y z a) :
    Work n x z a := hy.seq hz (.refl _ _) (.refl _ _)

def Work.save (hy : Work n x y a)
    (hz : Work n (fun i => (x i,y i)) z a) : Work n x z a := hy.keep.thenDo hz

def Work.finish (hy : Work n x y a) (hz : Fast n y z) : Work n x z a :=
  hy.seq hz (.refl _ _) ((Poly.const 1).within _)

def Fast.work (hy : Fast n x y) (a : I → Nat) : Work n x y a :=
  Work.budget hy ((Poly.const 1).within _)

def Fast.before (hy : Fast n x y) (hz : Work n y z a) : Work n x z a :=
  (hy.work a).thenDo hz

def Fast.feed (hy : Fast n x y) (hz : Fast n y z) : Fast n x z := hy.before hz

def Fast.pull (hy : Fast n x y) (p : J → I) :
    Fast (fun j => n (p j)) (fun j => x (p j)) (fun j => y (p j)) := Work.restrict p hy

def Fast.pair (hy : Fast n x y) (hz : Fast n x z) : Fast n x (fun i => (y i, z i)) :=
  Work.kpair hy hz (.refl _ _) (.refl _ _)

def Fast.fst {v : I → B × C} (hv : Fast n x v) : Fast n x (fun i => (v i).1) :=
  hv.before (Work.fst _)

def Fast.snd {v : I → B × C} (hv : Fast n x v) : Fast n x (fun i => (v i).2) :=
  hv.before (Work.snd _)

def Fast.id (x : I → A) : Fast n x x := Work.id _

def Fast.withEnv (hy : Fast n x y) :
    Fast n x (fun i => (x i, y i)) := (Fast.id _).pair hy

def Fast.attach (hy : Fast n x y) (v : I → C) :
    Fast n (fun i => (x i,v i)) y := (Fast.id _).fst.feed hy

def Fast.save (hy : Fast n x y) (hz : Work n (fun i => (x i,y i)) z t) :
    Work n x z t := hy.withEnv.before hz

def Fast.change (h : Fast n x y) {y' : I → B} (e : ∀ i, y i = y' i) :
    Fast n x y' := Work.change h e

def Fast.see [Sized B] (h : Fast n x y) (s : Small n y) : Known n x y := ⟨h,s⟩

def Fast.nat (h : Fast n x a) (p : Poly n a) : Known n x a := h.see p.small

def Fast.bool {v : I → Bool} (h : Fast n x v) : Known n x v := h.see (Poly.const 1)

def Fast.branch {p : I → Bool} (hp : Fast n x p)
    (ht : Work (fun i : {i // p i = true} => n i) (fun i => x i) (fun i => y i) (fun i => b i))
    (hf : Work (fun i : {i // p i = false} => n i) (fun i => x i) (fun i => y i) (fun i => b i)) :
    Work n x y b := hp.withEnv.before (.test ht hf)

def Fast.cond {p : I → Bool} {z : I → B} (hp : Fast n x p)
    (ht : Work n x y b) (hf : Work n x z b) :
    Work n x (fun i => if p i then y i else z i) b := by
  apply hp.branch
  · exact (ht.pull Subtype.val).change fun i => by simp [i.property]
  · exact (hf.pull Subtype.val).change fun i => by simp [i.property]

def Fast.choose {p : I → Bool} {z : I → B} (hp : Fast n x p)
    (ht : Fast n x y) (hf : Fast n x z) :
    Fast n x (fun i => if p i then y i else z i) := hp.cond ht hf

def Fast.get [Sized B] {v : I → B → C}
    (hv : Fast n x v) (hy : Known n x y) : Fast n x (fun i => v i (y i)) :=
  (hv.pair hy.fast).feed ((Work.get v y Sized.law).fast hy.small)

def Fast.lit (x : I → A) (z : Int) : Fast n x (fun _ => z) := Work.lit _ _

def Fast.nil (x : I → A) (B : Type) [Model B] : Fast n x (fun _ => ([] : List B)) := Work.nil _

def Fast.cons {xs : I → List B} (hy : Fast n x y) (h : Fast n x xs) :
    Fast n x (fun i => y i :: xs i) := (hy.pair h).before (.cons _ _)

def Fast.tail {xs : I → List B} (h : Fast n x xs) :
    Fast n x (fun i => (xs i).tail) := h.before (.tail _)

def Fast.head {xs : I → List B} (h : Fast n x xs) (hy : Fast n x y) :
    Fast n x (fun i => (xs i).headD (y i)) := (h.pair hy).before (.head _ _)

def Fast.empty {xs : I → List B} (h : Fast n x xs) :
    Fast n x (fun i => (xs i).isEmpty) := h.before (.empty _)

namespace Known
variable [Sized B] {v : I → B}

def pull (h : Known n x v) (p : J → I) :
    Known (fun j => n (p j)) (fun j => x (p j)) (fun j => v (p j)) :=
  ⟨h.fast.pull p,h.small.reindex p⟩

def attach (h : Known n x v) (a : I → C) :
    Known n (fun i => (x i,a i)) v := ⟨h.fast.attach a,h.small⟩

def change (h : Known n x v) {v' : I → B} (e : ∀ i, v i = v' i) :
    Known n x v' := funext e ▸ h

def pair [Sized C] (hv : Known n x v) (hz : Known n x z) :
    Known n x (fun i => (v i,z i)) := ⟨hv.fast.pair hz.fast,hv.small.pair hz.small⟩

def fst [Sized C] {p : I → B × C} (hp : Known n x p) :
    Known n x (fun i => (p i).1) := hp.fast.fst.see hp.small.fst

def snd [Sized C] {p : I → B × C} (hp : Known n x p) :
    Known n x (fun i => (p i).2) := hp.fast.snd.see hp.small.snd

def eq [DecidableEq B] (hv : Known n x v) (hy : Known n x y) :
    Fast n x (fun i => decide (v i = y i)) :=
  (hv.fast.pair hy.fast).feed ((Work.eq v y Sized.law).fast (Poly.add hv.small hy.small))

def int (x : I → A) (k : Int) : Known n x (fun _ => k) :=
  (Fast.lit _ _).see (.const _)

def cast (ha : Known n x a) : Known n x (fun i => (a i : Int)) :=
  (ha.fast.feed ((Work.cast a).fast ha.small)).see ha.small.cast

def toNat {z : I → Int} (h : Known n x z) : Known n x (fun i => (z i).toNat) :=
  (h.fast.feed ((Work.toNat z).fast h.small)).see h.small.toNat

def nat (x : I → A) (k : Nat) : Known n x (fun _ => k) :=
  ((int x k).toNat).change (fun _ => Int.toNat_natCast _)

def bool (x : I → A) (k : Bool) : Fast n x (fun _ => k) := by
  cases k
  · exact ((int x 0).eq (int x 1)).change fun _ => by decide
  · exact ((int x 0).eq (int x 0)).change fun _ => by decide

variable {f g : I → Int}

def compute (hf : Known n x f) (hg : Known n x g)
    {op : Int → Int → Int} (h : Arith op) : Fast n x (fun i => op (f i) (g i)) :=
  (hf.fast.pair hg.fast).feed ((Work.calc f g h).fast ((Poly.add hf.small hg.small).pow 2))

def iadd (hf : Known n x f) (hg : Known n x g) :
    Known n x (fun i => f i + g i) := (hf.compute hg .add).see (hf.small.iadd hg.small)

def isub (hf : Known n x f) (hg : Known n x g) :
    Known n x (fun i => f i - g i) := (hf.compute hg .sub).see (hf.small.isub hg.small)

def imul (hf : Known n x f) (hg : Known n x g) :
    Known n x (fun i => f i * g i) := (hf.compute hg .mul).see (hf.small.imul hg.small)

def idiv (hf : Known n x f) (hg : Known n x g) :
    Known n x (fun i => f i / g i) := (hf.compute hg .div).see (hf.small.idiv g)

def imod (hf : Known n x f) (hg : Known n x g) (p : ∀ i, 0 < g i) :
    Known n x (fun i => f i % g i) := (hf.compute hg .mod).see (hg.small.imod _ p)

def ile (hf : Known n x f) (hg : Known n x g) :
    Fast n x (fun i => decide (f i ≤ g i)) := by
  have h := (hf.compute hg .le).see (Small.int ((Small.const 1).le fun i => by split <;> decide))
  exact (h.eq (int x 1)).change fun i => by split <;> simp [*]

def add (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => a i + b i) :=
  (ha.cast.iadd hb.cast).toNat.change (fun _ => by rw [← Int.natCast_add, Int.toNat_natCast])

def sub (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => a i - b i) :=
  (ha.cast.isub hb.cast).toNat.change (fun _ => by omega)

def mul (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => a i * b i) :=
  (ha.cast.imul hb.cast).toNat.change (fun _ => by rw [← Int.natCast_mul, Int.toNat_natCast])

def div (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => a i / b i) :=
  (ha.cast.idiv hb.cast).toNat.change (fun _ => by rw [← Int.natCast_ediv, Int.toNat_natCast])

def mod (ha : Known n x a) (hb : Known n x b) (p : ∀ i, 0 < b i) :
    Known n x (fun i => a i % b i) :=
  (ha.cast.imod hb.cast (by simpa)).toNat.change
    (fun _ => by rw [← Int.natCast_emod, Int.toNat_natCast])

def le (ha : Known n x a) (hb : Known n x b) :
    Fast n x (fun i => decide (a i ≤ b i)) :=
  (ha.cast.ile hb.cast).change fun _ => by simp

end Known
end MSSC
