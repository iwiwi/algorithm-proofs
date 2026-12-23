module

public import Convolution.Wide.Steps

@[expose] public section
set_option autoImplicit false

/-! Arithmetic on signed values with a separate bound on operand width. -/

namespace MSSC.Wide

structure Value {A I : Type} [Model A] (n k : I → Nat) (x : I → A) (v : I → Int) where
  code : Work n x v (fun i => k i ^ 2)
  size : Within n (fun i => bits (v i).natAbs) k

namespace Value

variable {A B I J : Type} [Model A] [Model B] {n k b : I → Nat} {x : I → A} {u v : I → Int}

def read (h : Fast n x v) (hw : ∀ i, (v i).natAbs ≤ 2^b i) (hb : Within n b k) :
    Value n k x v := ⟨h.work _,bit_cost hw hb⟩

def short (h : Known n x v) (k : I → Nat) : Value n k x v :=
  ⟨h.fast.work _,(show Poly n (fun i => bits (v i).natAbs) from h.small).within _⟩

def lit (x : I → A) (v : Int) : Value n k x (fun _ => v) :=
  short (Known.int x v) k

def power (h : Known n x b) (hp : ∀ i, 0 < k i) (hw : Within n b k) :
    Value n k x (fun i => (2:Int)^b i) :=
  ⟨Wide.pow h hp hw,bit_cost (fun _ => by simp [Int.natAbs_pow]) hw⟩

def pull (h : Value n k x v) (p : J → I) :
    Value (fun z => n (p z)) (fun z => k (p z)) (fun z => x (p z)) (fun z => v (p z)) :=
  ⟨h.code.pull p,h.size.reindex p⟩

def member (h : Value n k x v) (l : I → List B) :
    Value (fun z : AtList l => n z.1) (fun z => k z.1) (fun z => (x z.1,z.2.val))
      (fun z => v z.1) :=
  ⟨(Work.fst _).seq (h.code.pull Sigma.fst) ((Poly.const 1).within _) (.refl _ _),
   h.size.reindex Sigma.fst⟩

def op (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) (a : Arithmetic) :
    Value n k x (fun i => a.apply (u i) (v i)) := by
  have hw := h.size.add g.size
  refine ⟨(h.code.both g.code).thenDo
    ((Work.atom _ (.compute a)).budget ((hw.squared hp).mono fun _ => Arithmetic.cost_le ..)),?_⟩
  exact (hw.add ((Poly.const 3).within _)).mono fun _ => arithmetic_bound ..

def add (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) :
    Value n k x (fun i => u i + v i) := h.op g hp .add

def sub (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) :
    Value n k x (fun i => u i - v i) := h.op g hp .sub

def mul (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) :
    Value n k x (fun i => u i * v i) := h.op g hp .mul

def div (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) :
    Value n k x (fun i => u i / v i) := h.op g hp .div

def mod (h : Value n k x u) (g : Value n k x v) (hp : ∀ i, 0 < k i) :
    Value n k x (fun i => u i % v i) := h.op g hp .mod

end Value
end MSSC.Wide
