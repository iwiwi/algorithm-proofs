module

public import Convolution.Ultra.Charge

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Visit all leaves in order, reading their data from the last
downward level. The stack and active lists are explicit loop state. -/

namespace MSSC.Ultra
open Heavy

variable {I A : Type} [Model A] {n t u a : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def visit (h : DigitTree n x q t u)
    (g : Fast n x (fun i => (q i).nodes (t i)))
    (hw : Credit n (dim q) u)
    (hr : Ready q r) (ha : Known n x a) (he : ∀ i, a i < 2^t i)
    (hs : Fast n x (fun i => (q i).state (r i) (t i) (a i))) :
    Work n x (fun i => (q i).state (r i) (t i) (a i+1))
      (fun i => charges (q i) (r i) (t i) (a i)) := by
  let d i := (q i).node (t i) (a i)
  let v i := (q i).before (r i) (t i) (a i)
  have dim (i) : (d i).n = (q i).n := Digit.node_dim ..
  have w (i) : (d i).w = u i := by
    simpa using Digit.node_width (h.size i) (Nat.le_refl (t i)) (a i)
  have z : Source n x d v := by
    refine ⟨readLine (m:=fun i => 2^t i) (f:=fun i j => ((q i).node (t i) j).data)
      g (defaultNode _) ha he,hs.snd,
      h.dimCode.poly.mono (fun i => Nat.le_of_eq (dim i)),?_,
      ⟨fun i => Digit.current (hr.full i) (t i) (a i),?_⟩⟩
    · have e : Heavy.dim d = Heavy.dim q := funext dim
      have f : width d = u := funext w
      rw [e,f]; exact hw
    · intro i; rw [dim]; exact Nat.le_trans (Digit.balance ..) (hr.count i)
  let y i := (x i,(d i).step (v i))
  have p := (Fast.id (n:=n) y).snd
  apply (z.step.keep.finish ((p.fst.cons (hs.fst.attach _)).pair p.snd)).change
  intro i
  unfold Digit.state
  rw [Digit.stack_next]
  rfl

def run (h : DigitTree n x q t u)
    (g : Fast n x (fun i => (q i).nodes (t i)))
    (hw : Credit n (dim q) u)
    (ht : ∀ i, 3*(q i).n ≤ t i) (hr : Ready q r) (hg : Fast n x r) :
    Work n x (fun i => (q i).stack (r i) (t i) (2^t i)) (traffic q) := by
  let m i := 2^t i
  let s i := (q i).state (r i) (t i)
  let f i := charges (q i) (r i) (t i)
  have hm : Known n x m := h.height.pow2
  have a : Fast n x (fun i => s i 0) := (Fast.nil x Table).pair hg
  have w : Work n x (fun i => s i (m i)) (traffic q) := by
    apply ((hm.fast.pair a).withEnv).before
    apply Work.budget _ (stream_cost h ht hr)
    apply Work.loop (s:=s) (t:=f)
    let y (p : Tick m) := (p.2.val,s p.1 p.2.val)
    let X (p : Tick m) := (x p.1,y p)
    have v := (h.pull (fun p : Tick m => p.1)).attach y
    have z := (Fast.id (n:=fun p : Tick m => n p.1) X).snd
    exact visit v (r:=fun p => r p.1) (g.tick m s) (hw.reindex Sigma.fst)
      ⟨fun _ => hr.full _,fun _ => hr.count _⟩
      (z.fst.see ((hm.small.reindex Sigma.fst).le fun p => Nat.le_of_lt p.2.isLt))
      (fun p => p.2.isLt) z.snd
  exact w.finish (Fast.id _).fst

def initial (h : DigitTree n x q t u) (ht : ∀ i, 3*(q i).n ≤ t i) :
    Work n x (fun i => complete (q i).n) (traffic q) := by
  have v : Within n (fun i => 2^(q i).n) (traffic q) :=
    .by_le fun _ => Nat.le_mul_of_pos_right _ (h.pos _)
  apply build (t:=fun _ s => 2^pop s) h.dimCode v
  · simp only [cube_power]
    apply h.layer_count.mono
    intro i
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (ht i))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  · have g := ((ShortRows.cube h.dimCode.poly).arg x).splits
    exact g.map (f:=fun _ => unmarked)
      ((Fast.id _).snd.fst.pair ((Fast.id _).snd.snd.pair (.lit _ 0)))

def solve (h : DigitTree n x q t u) (ht : ∀ i, 3*(q i).n ≤ t i)
    (hw : Credit n (dim q) u) (hg : Fast n x (fun i => (q i).data)) :
    Work n x (fun i => (q i).best (complete (q i).n)) (traffic q) := by
  let v i := ((q i).nodes (t i),complete (q i).n)
  let r i := complete (q i).n
  let w i := (q i).stack (r i) (t i) (2^t i)
  have e : Ready q r := ⟨fun _ => complete_full _,fun _ => Nat.le_of_eq (complete_volume _)⟩
  have g := (Fast.id (n:=n) (fun i => (x i,v i))).snd
  have a := run (h.attach v) g.fst hw ht e g.snd
  exact ((h.leaves hg).both (initial h ht)).save
    (a.save (((h.attach v).attach w).decode e.full (Fast.id _).snd))

end MSSC.Ultra
