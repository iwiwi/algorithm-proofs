module

public import Convolution.Wide.Search

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! On each refinement step the long arrays are scanned, converted to short
residues when testing a modulus, and charged to the same query budget. -/

namespace MSSC.Wide

structure Source {A I : Type} [Model A] (n : I → Nat) (x : I → A) (p : I → Input) where
  room : Room n (fun j => (p j).n) (fun j => (p j).b+1)
  get : Fast n x (fun j => (p j).data)

namespace Source
variable {A I : Type} [Model A] {n i : I → Nat} {x : I → A} {p : I → Input}

def dim (h : Source n x p) : Param n x (fun j => (p j).n) :=
  ⟨h.get.fst,h.room.dim⟩

def width (h : Source n x p) : Known n x (fun j => (p j).b) :=
  ⟨h.get.snd.fst,h.room.small.le fun _ => Nat.le_succ _⟩

theorem bound (n : I → Nat) (p : I → Input) (c : Nat) :
    Within n (fun j => (p j).b+c) (fun j => (p j).b+1) :=
  (Within.by_le (fun j => Nat.le_succ (p j).b)).add ((Poly.const c).within _)

def leading {f : I → Table} (h : Source n x p) (hi : Known n x i)
    (g : Fast n x f) (hg : ∀ j a, (f j a).natAbs < 2^(p j).b) :
    Work n x (fun j => prefixTable (p j).n (p j).b (i j+1) (f j))
      (fun j => peakRate (p j).n) := by
  let l j := cube (p j).n
  have hb : Within n (fun j => (p j).b) (fun j => (p j).b+1) := .by_le fun _ => Nat.le_succ _
  have s := Value.power h.width h.room.pos hb
  have m := (h.width.add (.nat _ 1)).sub (hi.add (.nat _ 1))
  have t := Value.power m h.room.pos (.by_le fun _ => Nat.sub_le ..)
  have a := (g.member l).get ((ShortRows.cube h.room.dim).arg x)
  have ha := Value.read a (fun _ => Nat.le_of_lt (hg ..)) (hb.reindex Sigma.fst)
  have hp := fun z : AtList l => h.room.pos z.1
  exact fill h.dim h.room.pos h.room.pay ((ha.add (s.member l) hp).div (t.member l) hp)

def stateValue (h : Source n x p) (he : ∀ j, i j ≤ (p j).b+1)
    (hh : Fast n x (fun j => (p j).state (i j))) :
    Value (fun z : Point (fun j => (p j).n) => n z.1) (fun z => (p z.1).b+1)
      (fun z => (x z.1,z.2.val)) (fun z => (p z.1).state (i z.1) z.2.val) :=
  Value.read ((hh.member _).get ((ShortRows.cube h.room.dim).arg x))
    (fun z => Input.state_bound _ _ (he z.1) _) ((bound n p 2).reindex Sigma.fst)

def query (h : Source n x p) (hi : Known n x i) (he : ∀ j, i j < (p j).b+1)
    (hh : Fast n x (fun j => (p j).state (i j))) (c : Int) (hc : c=0 ∨ c=1) :
    let q := fun j => (p j).query (i j) ((p j).state (i j)) c
    Certified (Act n (fun j => pace (p j).n) x (fun j => (q j).result)
      (fun j => ((p j).b+1) * peakRate (p j).n)) (ShortTable n (fun j => (q j).result)) := by
  intro q
  have hf := h.leading hi h.get.snd.snd.fst (fun _ => Input.smallF _)
  have hg := h.leading hi h.get.snd.snd.snd (fun _ => Input.smallG _)
  have a := h.stateValue (fun j => Nat.le_of_lt (he j)) hh
  have hp := fun z : Point (fun j => (p j).n) => h.room.pos z.1
  have hz : Work n x (fun j => threshold (p j).n ((p j).state (i j)) c)
      (fun j => peakRate (p j).n) :=
    fill h.dim h.room.pos h.room.pay (((Value.lit _ 2).mul a hp).add (.lit _ c) hp)
  have wb := h.width.add (.nat _ 4)
  have hd : Work n x (fun j => (q j).data) (fun j => peakRate (p j).n) :=
    (h.dim.fast.work _).both ((wb.fast.work _).both (hf.both (hg.both hz)))
  have hv : Have n (fun j => (p j).b+1) (fun j => (q j).data) q :=
    ⟨h.room.shelf,Fast.id _,wb.small,bound n p 4,fun j => Input.query_bound _ _ (he j) c hc⟩
  obtain ⟨a,b⟩ := hv.answer
  exact ⟨((hd.budget h.room.once).act _).thenDo a,b⟩

end Source
end MSSC.Wide
