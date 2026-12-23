module

public import Convolution.Wide.Value

@[expose] public section
set_option autoImplicit false

/-! Linear charges for a long value and a short multiplier or divisor,
and for operations with a linear bit bound on both inputs. -/

namespace MSSC.Wide

structure Long {A I : Type} [Model A] (n k : I → Nat) (x : I → A) (v : I → Int) where
  code : Work n x v k
  size : Within n (fun i => bits (v i).natAbs) k

namespace Long

variable {A B I J : Type} [Model A] [Model B] {n k b : I → Nat} {x : I → A} {u v : I → Int}

def read (h : Fast n x v) (hw : ∀ i, (v i).natAbs ≤ 2^b i) (hb : Within n b k) :
    Long n k x v := ⟨h.work _,bit_cost hw hb⟩

def short (h : Known n x v) (k : I → Nat) : Long n k x v :=
  ⟨h.fast.work _,(show Poly n (fun i => bits (v i).natAbs) from h.small).within _⟩

def lit (x : I → A) (v : Int) : Long n k x (fun _ => v) :=
  short (Known.int x v) k

def pull (h : Long n k x v) (p : J → I) :
    Long (fun z => n (p z)) (fun z => k (p z)) (fun z => x (p z)) (fun z => v (p z)) :=
  ⟨h.code.pull p,h.size.reindex p⟩

def attach (h : Long n k x v) (y : I → B) : Long n k (fun i => (x i,y i)) v :=
  ⟨(Work.fst _).seq h.code ((Poly.const 1).within _) (.refl _ _),h.size⟩

def member (h : Long n k x v) (l : I → List B) :
    Long (fun z : AtList l => n z.1) (fun z => k z.1) (fun z => (x z.1,z.2.val))
      (fun z => v z.1) :=
  (h.pull Sigma.fst).attach _

def op (h : Long n k x u) (g : Long n k x v) (a : Arithmetic)
    (ha : ∀ s t, a.cost s t = s+t) :
    Long n k x (fun i => a.apply (u i) (v i)) := by
  have hw := h.size.add g.size
  refine ⟨(h.code.both g.code).thenDo ((Work.atom _ (.compute a)).budget ?_),?_⟩
  · simp only [ha]; exact hw
  · exact (hw.add ((Poly.const 3).within _)).mono fun _ => arithmetic_bound ..

def mixed (h : Long n k x u) (g : Known n x v) (a : Arithmetic)
    (ha : ∀ s t, a.cost s t = s*t) :
    Long n k x (fun i => a.apply (u i) (v i)) := by
  have hs : Poly n (fun i => bits (v i).natAbs) := g.small
  refine ⟨(h.code.both (g.fast.work _)).thenDo ((Work.atom _ (.compute a)).budget ?_),?_⟩
  · simp only [ha]; exact h.size.factor hs
  · exact ((h.size.add (hs.within k)).add ((Poly.const 3).within _)).mono fun _ => arithmetic_bound ..

def add (h : Long n k x u) (g : Long n k x v) : Long n k x (fun i => u i + v i) :=
  h.op g .add fun _ _ => rfl

def sub (h : Long n k x u) (g : Long n k x v) : Long n k x (fun i => u i - v i) :=
  h.op g .sub fun _ _ => rfl

def mul (h : Long n k x u) (g : Known n x v) : Long n k x (fun i => u i * v i) :=
  h.mixed g .mul fun _ _ => rfl

def div (h : Long n k x u) (g : Known n x v) : Long n k x (fun i => u i / v i) :=
  h.mixed g .div fun _ _ => rfl

def mod (h : Long n k x u) (g : Known n x v) : Long n k x (fun i => u i % v i) :=
  h.mixed g .mod fun _ _ => rfl

def shift (h : Long n k x u) (g : Work n x b k) (hb : Within n b k) (up : Bool) :
    Long n k x (fun i => dyadic up (u i) (b i)) := by
  have c := (h.size.add hb).add ((Poly.const 2).within k)
  refine ⟨(h.code.both g).thenDo ((Work.atom _ (.move up)).budget c),?_⟩
  apply (c.add ((Poly.const 3).within _)).mono
  intro i
  have hw : bits ((2:Int)^b i).natAbs = b i+2 := by simp [Int.natAbs_pow,bits]
  have ha := arithmetic_bound (if up then .mul else .div) (u i) ((2:Int)^b i)
  rw [hw] at ha
  cases up <;> simp only [dyadic,Bool.false_eq_true,↓reduceIte,Arithmetic.apply] at * <;> omega

def shl (h : Long n k x u) (g : Work n x b k) (hb : Within n b k) :
    Long n k x (fun i => u i * (2:Int)^b i) := h.shift g hb true

def shr (h : Long n k x u) (g : Work n x b k) (hb : Within n b k) :
    Long n k x (fun i => u i / (2:Int)^b i) := h.shift g hb false

def radix (g : Work n x b k) (hb : Within n b k) : Long n k x (fun i => (2:Int)^b i) := by
  simpa only [Int.one_mul] using (lit x 1).shl g hb

def cast (g : Work n x b k) (hb : Within n b k) : Long n k x (fun i => (b i:Int)) := by
  have h : Within n (fun i => bits (b i)) k :=
    (hb.add ((Poly.const 2).within k)).mono fun i => by
      simpa only [Int.natAbs_natCast] using
        bit_bound (u:=(b i:Int)) (b:=b i) (by rw [Int.natAbs_natCast]; exact Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨g.thenDo ((Work.cast b).budget h),?_⟩
  simpa only [Int.natAbs_natCast] using h

def toNat (h : Long n k x u) : Work n x (fun i => (u i).toNat) k :=
  h.code.thenDo ((Work.toNat u).budget h.size)

def eq (h : Long n k x u) (g : Long n k x v) :
    Work n x (fun i => decide (u i = v i)) k :=
  (h.code.both g.code).thenDo ((Work.eq u v Sized.law).budget (h.size.add g.size))

def charge (h : Long n k x u) (hc : Within n k b) : Long n b x u :=
  ⟨h.code.budget hc,h.size.trans hc⟩

def move (h : Long n k x u) (g : Known n x b) (hb : Within n b k) (up : Bool) :
    Long n k x (fun i => dyadic up (u i) (b i)) := by
  exact h.shift (g.fast.work _) hb up

def up (h : Long n k x u) (g : Known n x b) (hb : Within n b k) :
    Long n k x (fun i => u i * (2:Int)^b i) := h.move g hb true

def down (h : Long n k x u) (g : Known n x b) (hb : Within n b k) :
    Long n k x (fun i => u i / (2:Int)^b i) := h.move g hb false

def power (h : Known n x b) (hb : Within n b k) : Long n k x (fun i => (2:Int)^b i) := by
  have a := (lit x 1).up h hb
  simpa only [Int.one_mul] using a

end Long
end MSSC.Wide
