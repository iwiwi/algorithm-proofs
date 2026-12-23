module

public import Convolution.Digits.Line

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! One downward edge pays for reading its whole parent. Both halves
use shifts. The program never divides two full-width integers. -/

namespace MSSC.Heavy
open Wide

variable {A I : Type} [Model A] {n d w : I → Nat} {x : I → A} {q : I → Digit}
    {u : I → Int} {f : I → Table} {b : I → Bool}

def halfInt (hw : Fast n x w) : Long n w x (fun i => ((w i/2:Nat):Int)) := by
  have a := (Long.cast (hw.work _) (.refl n w)).div (.int _ 2)
  simpa only [Int.natCast_ediv,Int.cast_ofNat_Int] using a

def halfValue (h : Long n w x u) (hw : Fast n x w) (hb : Fast n x b) :
    Long n w x (fun i => takeHalf (b i) (w i/2) (u i)) := by
  have t := (halfInt hw).toNat.change fun _ => Int.toNat_natCast _
  have he : Within n (fun i => w i/2) w := .by_le fun _ => Nat.div_le_self ..
  have v := h.shr t he
  have g := h.sub (v.shl t he)
  have eq (i) : u i-u i/(2:Int)^(w i/2)*(2:Int)^(w i/2) = u i%(2:Int)^(w i/2) := by
    rw [Int.emod_def,Int.mul_comm]
  refine ⟨(hb.cond v.code g.code).change ?_,?_⟩
  · intro i; simp [takeHalf,eq]
  · apply (v.size.add g.size).mono
    intro i
    unfold takeHalf
    split
    · exact Nat.le_add_right ..
    · rw [← eq i]; exact Nat.le_add_left ..

def divideTable (hf : Fast n x f) (hd : Param n x d) (hw : Fast n x w)
    (hp : ∀ i, 0 < w i) (hb : Fast n x b)
    (he : ∀ i a, 0 ≤ f i a ∧ f i a < (2:Int)^w i) :
    Work n x (fun i => halfTable (b i) (d i) (w i) (f i)) (fun i => 2^d i*w i) := by
  let l i := cube (d i)
  have a := (hf.member l).get ((ShortRows.cube hd.poly).arg x)
  have u := Long.read a (fun _ => bound_digit (he ..))
    (Within.refl (fun p : Wide.Point d => n p.1) (fun p => w p.1))
  exact Long.fill hd hp (.refl _ _) (halfValue u (hw.member l) (hb.member l))

def divide (h : Fast n x (fun i => (q i).data)) (hd : Poly n (dim q))
    (hp : ∀ i, 0 < (q i).w) (hb : Fast n x b) :
    Work n x (fun i => ((q i).half (b i)).data) (fun i => 2^(q i).n*(q i).w) := by
  have d : Param n x (dim q) := ⟨h.fst,hd⟩
  have w : Fast n x (width q) := h.snd.fst
  have u := h.snd.snd
  have a := divideTable u.fst d w hp hb (fun i => (q i).left)
  have c := divideTable u.snd d w hp hb (fun i => (q i).right)
  have u := Long.cast (w.work _) (.refl n (width q))
  have t := halfInt w
  have e := (u.sub t).toNat.change (y':=fun i => (q i).w-(q i).w/2) (fun _ => by unfold width; omega)
  have v := hb.cond e (t.toNat.change (fun _ => Int.toNat_natCast _))
  have g := v.weaken (b:=fun i => 2^(q i).n*(q i).w)
    (fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact (d.fast.work _).both (g.both (a.both c))

end MSSC.Heavy
