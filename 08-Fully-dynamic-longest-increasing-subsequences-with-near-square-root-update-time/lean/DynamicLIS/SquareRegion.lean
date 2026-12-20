module

public import DynamicLIS.MachineFlight
public import DynamicLIS.SquareRound

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

structure Region (K : Type) where
  heap : Heap K
  root : Ref K

structure Store (K : Type) where
  live : Region K
  shadow : Region K

variable {R S T : Region K} {D : Store K}

def Region.fresh : Region K := ⟨⟨0,fun _ => (.num 0,.num 0)⟩,.num 0⟩

def Region.discard (R : Region K) : Region K := ⟨R.heap.clear,.num 0⟩

def Region.cons (R : Region K) (r : Ref K) : Region K :=
  ⟨R.heap.push r R.root,.ptr R.heap.used⟩

def Region.read (R : Region K) : Ref K × Ref K :=
  match R.root with
  | .ptr i => R.heap.read i
  | _ => (.num 0,.num 0)

def Region.fst (R : Region K) : Region K := ⟨R.heap,R.read.1⟩
def Region.snd (R : Region K) : Region K := ⟨R.heap,R.read.2⟩

def Region.safe (R : Region K) (W : Nat) :=
  Clean W R.heap ∧ Sized W R.heap.used R.root

structure Rep (W : Nat) (R : Region K) (x : Value K) : Prop where
  safe : R.safe W
  data : At R.heap R.root x

theorem Rep.fresh : Rep W (Region.fresh : Region K) (.nat 0) :=
  ⟨⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi),Sized.nat (Nat.zero_le _)⟩,.num _⟩

theorem Rep.discard (R : Region K) : Rep W R.discard (.nat 0) :=
  ⟨⟨R.heap.clear_clean _,Sized.nat (Nat.zero_le _)⟩,.num _⟩

theorem Rep.fits (hr : Rep W R x) : Machine.Fits W x := hr.data.fits hr.safe.1 hr.safe.2

theorem Rep.cons (hr : Rep W R x) (ha : At R.heap r y) (hf : Machine.Fits W y) :
    Rep W (R.cons r) (.pair y x) :=
  ⟨⟨hr.safe.1.push (ha.sized hf) hr.safe.2,Nat.lt_succ_self _⟩,ha.push hr.data⟩

theorem Rep.keep (hr : Rep W R x) (hm : Keeps R.heap g) (hg : Clean W g) :
    Rep W ⟨g,R.root⟩ x :=
  ⟨⟨hg,hr.safe.2.mono hm.1⟩,hr.data.keep hm⟩

theorem Rep.split (hr : Rep W R (.pair x y)) : Rep W R.fst x ∧ Rep W R.snd y := by
  have hf := hr.fits
  obtain ⟨i,a,c,hp,_,he,ha,hc⟩ := hr.data.fields
  have hr' : R.read=(a,c) := by simp only [Region.read,hp,he]
  unfold Region.fst Region.snd
  rw [hr']
  exact ⟨⟨⟨hr.safe.1,ha.sized hf.1⟩,ha⟩,⟨⟨hr.safe.1,hc.sized hf.2⟩,hc⟩⟩

theorem Rep.nat (hr : Rep W R (.nat i)) : R.root=.num i ∧ i≤W :=
  ⟨hr.data.nat_eq,Value.fits_nat.mp hr.fits⟩

theorem Rep.flag (hr : Rep W R (.ofBool last)) : R.root=.ofBool last :=
  hr.data.num_eq

theorem Rep.code (hr : Rep W R x) (hi : i≤W) :
    Rep W (R.cons (.num i)) (.pair (.nat i) x) :=
  hr.cons (.num _) (Value.fits_nat.mpr hi)

theorem Rep.prepend (hr : Rep W R (letters xs)) (A : K) :
    Rep W (R.cons (.key A)) (letters (A::xs)) :=
  hr.cons (.key A) trivial

def Store.report (D : Store K) :=
  match D.live.fst.root with
  | .num i => i.toNat
  | _ => 0

theorem Rep.report [LT K] [DecidableLT K] (hr : Rep W D.live (primaryOf b i ws p)) :
    D.report=(tails ws).length := by
  have he := hr.split.1.nat.1
  rw [Store.report,he]
  rfl

end DynamicLIS.Square.Dual
