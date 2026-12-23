module

public import Convolution.Heavy.Offsets

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Charge the target tags, the product of selected moduli and
the final reduction of all operands. -/

namespace MSSC.Heavy

open Wide

abbrev locked {I : Type} (q : I → Digit) (z : I → Table) :=
  fun i => (q i).lock (z i)

abbrev Reduced := Nat × Pairing × Table

def Digit.reduced (q : Digit) (z : Table) : Reduced :=
  (q.lock z,q.entry (q.lock z),red q.n z (q.lock z))

variable {A B I : Type} [Model A] [Model B] {n p : I → Nat} {x : I → A}
    {q : I → Digit} {z : I → Table}

def Given.tags (h : Given n x q) :
    Work n x (fun i => tags (q i).w) (width q) := by
  have a := Long.power h.wid (.refl n _)
  have t := ((Long.lit _ (-1)).sub a).code
  have u := ((Long.lit _ 1).sub a).code
  apply (t.both u).finish
  have g := Fast.id (n:=n) (fun i => (-1-(2:Int)^(q i).w,1-(2:Int)^(q i).w))
  exact (Fast.lit _ (-1)).cons ((Fast.lit _ 1).cons (g.fst.cons (g.snd.cons (.nil _ _))))

structure Target {A I : Type} [Model A] (n : I → Nat) (x : I → A) (q : I → Digit) (z : I → Table) where
  data : Given n x q
  get : Fast n x z
  bound : ∀ i, Bounded (q i) (z i)

namespace Target

def attach (h : Target n x q z) (a : I → B) :
    Target n (fun i => (x i,a i)) q z := ⟨h.data.attach _,h.get.attach _,h.bound⟩

def task (h : Target n x q z) :
    Work n x (fun i => (q i).task (z i)) (base q) := by
  have u := h.data.get.snd.snd
  have v : Within n (width q) (base q) := .by_le fun _ =>
    Nat.le_mul_of_pos_right _ (peak_positive _)
  exact (u.fst.work _).both ((u.snd.work _).both
    ((h.get.work _).both (h.data.tags.budget v)))

def search (h : Target n x q z) :
    Certified (Act n (speed q) x (locked q z) (base q)) (Small n (locked q z)) := by
  let r i := (q i).task (z i)
  have p : Chunks.Bundle n (width q) (fun i => (x i,r i)) (dim q)
      (fun i => (q i).w+2) r :=
    ⟨h.data.shelf,h.data.dimension.attach r,(h.data.wid.add (.nat _ 2)).attach r,
     (Within.refl _ _).add ((Poly.const 2).within _),(Fast.id _).snd,
     Poly.const 4,fun i => (h.bound i).short⟩
  obtain ⟨g,u⟩ := p.lock
  exact ⟨h.task.saveAct g,u⟩

def reduce (h : Target n x q z) (hp : Known n x p) :
    Work n x (fun i => red (q i).n (z i) (p i)) (space q) := by
  let l := masks q
  have a := (h.get.member l).get ((ShortRows.cube h.data.poly).arg _)
  apply Long.fill h.data.dimension h.data.pos h.data.shelf.pay
  exact (Long.read a (fun i => h.bound _ _) ((Within.refl _ _).add
    ((Poly.const 2).within _))).mod (hp.cast.member l)

def run (h : Target n x q z) :
    Certified (Act n (speed q) x (fun i => (q i).reduced (z i)) (base q))
      (Small n (locked q z)) := by
  obtain ⟨g,u⟩ := h.search
  let y i := (x i,locked q z i)
  have p := (Fast.id (n:=n) y).snd.see u
  have k := h.attach (locked q z)
  refine ⟨g.saveLocal ?_,u⟩
  exact (p.fast.work _).both (((k.data.entry p).both (k.reduce p)).budget h.data.shelf.once)

end Target
end MSSC.Heavy
