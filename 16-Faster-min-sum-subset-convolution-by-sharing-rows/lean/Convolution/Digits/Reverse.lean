module

public import Convolution.Digits.Ascend

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The leaf loop uses a stack of answers. Charge reversal before
building the index for the first upward level. -/

namespace MSSC.Heavy

variable {A B I : Type} [Model A] [Model B] {zeta n t b : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows} {d : I → B} {l : I → List B}

def reverse (h : Fast n x l) (g : Fast n x d) (hl : Known n x (fun i => (l i).length))
    (hw : Within n (fun i => (l i).length) b) :
    Work n x (fun i => (l i).reverse) b := by
  let a i := (l i).length
  let f i j := ((l i).drop j,((l i).take j).reverse)
  have z : Work n x (fun i => f i (a i)) b := by
    refine Wide.steps (k:=fun _ => 1) f (hl.fast.work _) hl.small ?_ ?_ hw
      (by simp only [Nat.mul_one]; exact hw)
    · exact ((h.pair (.nil _ B)).work _).change fun _ => by simp [f]
    · let X (p : Tick a) := (x p.1,p.2.val,f p.1 p.2.val)
      have z := (Fast.id (n:=fun p : Tick a => n p.1) X).snd.snd
      have y := z.fst.head (g.tick a f)
      apply (z.fst.tail.pair (y.cons z.snd)).change
      intro p
      have e : p.2.val < (l p.1).length := p.2.isLt
      simp only [X,f,List.drop_eq_getElem_cons e,List.tail_cons,List.headD_cons,
        List.take_succ_eq_append_getElem e,List.reverse_append,List.reverse_singleton,
        List.singleton_append]
  exact z.finish ((Fast.id _).snd.change (fun _ => by simp [a,f]))

def Digit.stack (q : Digit) (r : Rows) (t i : Nat) :=
  ((List.range i).map (q.answer r t)).reverse

theorem Digit.stack_next (q : Digit) (r : Rows) (t i : Nat) :
    q.stack r t (i+1) = q.answer r t i :: q.stack r t i := by
  simp [stack,List.range_succ]

def DigitTree.restore (h : DigitTree n x q t zeta)
    (g : Fast n x (fun i => (q i).stack (r i) (t i) (2^t i))) :
    Work n x (fun i => (q i).values (r i) (t i)) (traffic q) := by
  let z i := (q i).stack (r i) (t i) (2^t i)
  have e (i) : (z i).length = 2^t i := by simp [z,Digit.stack]
  have hl : Known n x (fun i => (z i).length) := h.height.pow2.change fun i => (e i).symm
  have w := reverse g (Fast.zeroTable _ (B:=Mask)) hl
    (h.layer_count.mono (fun i => Nat.le_of_eq (e i)))
  exact storeLine (f:=fun i => (q i).answer (r i) (t i)) h.height.pow2 h.layer_count
    (w.change fun _ => by simp [Digit.stack])

def DigitTree.decode (h : DigitTree n x q t zeta) (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).stack (r i) (t i) (2^t i))) :
    Work n x (fun i => (q i).best (r i)) (traffic q) :=
  (h.restore g).save ((h.attach _).root (r:=r) hr (Fast.id _).snd)

end MSSC.Heavy
