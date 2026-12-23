module

public import Convolution.Heavy.Trial

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The full per-row center computation. Only the selected item
requires long arithmetic after the residue cache is populated. -/

namespace MSSC.Heavy

def anchorCost (q : Digit) (l : List Item) (m : Int) :=
  l.length + q.w + losses l q.val m * lanes q.n

def pivot (q : Digit) (l : List Item) := winner l (pass q.w l q.val) blank

namespace Row

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item}

def selected (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hc : Fast n x (fun i => (q i).cache)) (m : I → Int) :
    Act n (speed q) x (fun i => pivot (q i) (l i))
      (fun i => anchorCost (q i) (l i) (m i)) := by
  let b i := anchorCost (q i) (l i) (m i)
  let t i := (l i).length
  let y i := (x i,t i)
  have w : Within n (scanCost q l) b := .by_le fun _ => Nat.le_add_right ..
  have z := h.attach t
  have len := (Fast.id (n:=n) y).snd.see h.small
  obtain ⟨g,u⟩ := z.histogram (hp.attach t) len (hc.attach t)
  have a := (z.attach (counts q l)).screen ((hp.attach t).attach _)
    (len.attach _) ((hc.attach t).attach _) (Fast.id _).snd u
  have f := choose a (len.attach _) (emptyItem _) m
  apply ((h.length.budget ((Within.by_le fun _ => Nat.le_add_right ..).trans w)).act _).save
  apply ((g.budget w).act _).save
  apply f.weaken
  intro i
  have he : (q i).w = lanes (q i).n * lanes (q i).n := h.data.wide i
  unfold b anchorCost
  omega

def anchor (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hc : Fast n x (fun i => (q i).cache)) (m : I → Int) :
    Act n (speed q) x (fun i => center (q i).w (l i) (q i).val blank)
      (fun i => anchorCost (q i) (l i) (m i)) := by
  let a i := pivot (q i) (l i)
  have hs : Small n a := h.short.at_mem fun _ => (first_ok (h.pos _) _).1
  apply (h.selected hp hc m).saveLocal
  have g := (h.data.attach a).value ((Fast.id _).snd.see hs)
  exact g.code.weaken fun _ => Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)

end Row
end MSSC.Heavy
