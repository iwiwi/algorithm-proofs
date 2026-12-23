module

public import Convolution.Flow.Ledger

@[expose] public section
set_option autoImplicit false

/-! The outer scans and adaptive loops pay the sum of the peak
allowances of their subroutines. -/

namespace MSSC
variable {I A B C : Type} [Model A] [Model B] [Model C]
    {n r v b : I → Nat} {x : I → A} {l : I → List Nat} {xs : I → List B}

def Act.iterate (s : I → Nat → B) (hr : Fast n x r) (hp : Poly n r)
    (h0 : Act n v x (fun i => s i 0) b)
    (body : Act (fun p : Tick r => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1)) (fun p => b p.1)) :
    Act n v x (fun i => s i (r i)) b := by
  have hi := ((Work.id (n := n) x).act v).kpair
    ((hr.act v b).kpair h0 (.refl _ _) (.refl _ _)) ((Poly.const 1).within b) (.refl _ _)
  apply hi.thenDo
  apply (Act.loop (s := s) (t := fun i _ => b i) body).budget
  have hbits := hp.small.bits_nat
  apply Within.ofFactor (hp.mul (hbits.add (.const 1)))
  intro i
  simp only [Function.comp_apply]
  rw [Nat.mul_assoc]
  have w : mass (List.range (r i)) (fun j => b i + bits j) ≤
      (List.range (r i)).length * ((bits (r i) + 1) * (b i + 1)) := by
    apply mass_bound
    intro j hj
    have := bits_mono (Nat.le_of_lt (List.mem_range.mp hj))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  simpa only [List.length_range] using w

def Act.back (s : I → List Nat → B) (h : Known n x l)
    (h₀ : Act n v x (fun i => s i []) b)
    (hs : Act (fun z : Back l => n z.1) (fun z => v z.1)
      (fun z => (x z.1,z.2.val,s z.1 (tailAt l z)))
      (fun z => s z.1 (factorAt l z :: tailAt l z)) (fun z => b z.1)) :
    Act n v x (fun i => s i (l i)) b := by
  let r i j := s i (lastPart (l i) j)
  have h0 : Act n v x (fun i => r i 0) b := h₀.change fun _ => by simp [r,lastPart]
  have hh := Act.iterate r h.length.fast h.small.length h0
    (hs.change fun z => by simp only [r,lastPart_succ z.2.isLt,tailAt,factorAt])
  exact hh.change fun _ => by simp [r,lastPart]

def Act.collect {f : I → B → C} {w : I → B → Nat}
    (hxs : Act n v x xs b)
    (hf : Act (fun p : AtList xs => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hc : Within n (fun i => mass (xs i) (fun v => w i v + 1)) b) :
    Act n v x (fun i => (xs i).map (f i)) b :=
  hxs.save ((Act.each (f := f) (t := w) hf).budget hc)

def Act.concat {f : I → B → List C} {w : I → B → Nat}
    (hxs : Act n v x xs b)
    (hf : Act (fun p : AtList xs => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hc : Within n (fun i => mass (xs i) (fun v => w i v + 1)) b)
    (hl : Within n (fun i => (xs i).length + (List.flatMap (f i) (xs i)).length) b) :
    Act n v x (fun i => (xs i).flatMap (f i)) b := by
  have h := hxs.collect (f := f) (w := w) hf hc
  apply (h.thenDo (((Work.flatten (fun i => (xs i).map (f i))).budget ?_).act v)).change
  · intro i; simp [List.flatMap_def]
  simp only [mass_map, mass_add, mass_const, Nat.mul_one]
  exact (Within.by_le (fun i => by rw [length_bind, List.length_map, Nat.add_comm]; exact Nat.le_refl _)).trans hl

def Act.saveLocal {y : I → B} {z : I → C} (h : Act n v x y b)
    (g : Work n (fun i => (x i,y i)) z b) : Act n v x z b := h.save (g.act v)

def Work.saveAct {y : I → B} {z : I → C} (h : Work n x y b)
    (g : Act n v (fun i => (x i,y i)) z b) : Act n v x z b := (h.act v).save g

def Batch.minimizeAct [Sized B] {y : I → B} {c : I → Nat} {f : I → B → Nat}
    (h : Batch n x xs b) (hs : ShortRows n xs) (hb : Small n b) (hv : Known n x y)
    (hf : Act (fun p : AtList xs => n p.1) (fun p => v p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => c p.1))
    (sf : Small (fun p : AtList xs => n p.1) (fun p => f p.1 p.2.val))
    (hc : Within n (fun i => (xs i).length * c i) b) :
    Act n v x (fun i => MSSC.select (xs i) (y i) (f i)) b := by
  let k i z := (z,f i z)
  let l i := (xs i).map (k i)
  have hm := (h.code.act v).collect (f := k) (w := fun i _ => c i)
    (((Fast.id _).snd.act _ _).both hf)
    (by simp only [mass_const,Nat.mul_add,Nat.mul_one];exact hc.add h.count)
  have hx : Batch n (fun i => (x i,l i)) l b :=
    ⟨(Fast.id _).snd.work _,by simp only [l,List.length_map]; exact h.count⟩
  exact (hm.saveLocal (hx.cheapest (.image (Small.pair hs sf)) hb
    ((hv.pair (.nat _ 0)).attach l))).finish (Fast.id _).fst

end MSSC
