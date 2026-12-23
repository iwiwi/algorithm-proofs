module

public import Convolution.Chunks.Restart
public import Convolution.Reserve.Traces

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Advancing by one leading bit, including the two equality tests. -/

namespace MSSC.Chunks
open Wide

variable {A I : Type} [Model A] {n i j k w : I → Nat} {x : I → A}
    {p : I → Input} {r u : I → Data}

def pick {v a b : I → Int} (h : Long n k x v) (g : Known n x a) (q : Known n x b) :
    Long n k x (fun z => selectValue (v z) (a z) (b z)) := by
  have d := h.add h
  have two := d.add (.lit _ 2)
  have one := d.add (.lit _ 1)
  have f := (g.eq (.int _ 0)).cond ((q.eq (.int _ 0)).cond two.code one.code) d.code
  refine ⟨f.change (fun _ => by simp [selectValue,Int.two_mul]),?_⟩
  apply ((two.size.add one.size).add d.size).mono
  intro z
  unfold selectValue
  rw [Int.two_mul]
  split
  · split <;> omega
  · omega

def Base.select (h : Base n x p) (he : ∀ z, j z < (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z))) (g : Bundle n k x (dim p) w u) :
    Act n (speed p) x (fun z => support (cube (p z).n) fun s =>
      selectValue ((p z).state (j z) s) ((u z).answer (p z).n (w z) 0 s)
        ((u z).answer (p z).n (w z) 1 s)) (bill p k) := by
  obtain ⟨a,sa⟩ := g.answer (Fast.lit _ 0) (fun _ => by unfold near; omega)
  obtain ⟨b,sb⟩ := g.answer (Fast.lit _ 1) (fun _ => by unfold near; omega)
  let v z := ((u z).answer (p z).n (w z) 0,(u z).answer (p z).n (w z) 1)
  let l z := cube (p z).n
  let X z := (x z,v z)
  have sk := (ShortRows.cube h.shelf.dim).arg X
  have hv := (Fast.id (n:=n) X).snd.member l
  have hd := (h.attach v).state (fun z => Nat.le_of_lt (he z)) (hh.attach v)
  have h₁ := hv.fst.read (sa.pull Sigma.fst) sk
  have h₂ := hv.snd.read (sb.pull Sigma.fst) sk
  apply (a.both b).saveLocal
  exact Long.fill (h.dimension.attach v) h.shelf.pos (h.shelf.pay.trans g.shelf.once)
    (pick hd h₁ h₂)

def Window.step (h : Window n x p i w r) (hj : Known n x j)
    (ha : ∀ z, i z ≤ j z) (he : ∀ z, j z < (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z))) (g : Shelf n (dim p) k)
    (len : ∀ z, j z-i z+1 ≤ k z) :
    Act n (speed p) x (fun z => (p z).state (j z+1)) (bill p k) := by
  let u z := atStep (p z) (r z) (i z) (j z)
  let a z := w z+2+(j z-i z+1)
  have hd := (hj.sub h.index).add (.nat _ 1)
  have hv : Known n x a := (h.wid.known.add (.nat _ 2)).add hd
  have hb : Within n a k := ((h.wid.poly.add (.const 2)).within k).add (.by_le len)
  have hc : Poly n (fun z => (u z).tags.length) := by
    simp only [u,atStep,Chunks.load,Data.tags,List.length_map]; exact h.count
  have hs : ∀ z, Short (u z) (a z) := fun z => (h.size z).step (ha z) (he z)
  have cl : Work n x u (unitCost p) :=
    h.load (hj.add (.nat _ 1)) hd (.by_le fun z => by
      have := he z; unfold width; omega) (h.base.twice (fun z => Nat.le_of_lt (he z)) hh)
  have bu : Bundle n k (fun z => (x z,u z)) (dim p) a u :=
    ⟨g,h.base.dimension.attach _,hv.attach u,hb,(Fast.id _).snd,hc,hs⟩
  exact ((cl.budget g.once).saveAct ((h.base.attach u).select he (hh.attach u) bu)).change
    fun z => (h.valid z).advance (ha z) (he z) (a z)

def Window.advance (h : Window n x p i w r) (hj : Known n x j)
    (ha : ∀ z, i z ≤ j z) (he : ∀ z, j z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z))) (g : Shelf n (dim p) k)
    (len : ∀ z, j z-i z+1 ≤ k z) :
    Act n (speed p) x (fun z => (p z).state (min (j z+1) ((p z).b+1))) (bill p k) := by
  let test z := decide (j z + 1 ≤ (p z).b+1)
  have code : Fast n x test := (hj.add (.nat _ 1)).le h.base.num
  apply code.branchAct
  · let Z := {z // test z = true}
    have lt (z : Z) : j z.val < (p z.val).b+1 := of_decide_eq_true z.property
    apply ((h.pull Subtype.val).step (hj.pull Subtype.val) (fun _ => ha _) lt
      (hh.pull Subtype.val) (g.pull Subtype.val) (fun _ => len _)).change
    intro z; rw [Nat.min_eq_left (lt z)]
  · apply ((hh.pull Subtype.val).act _ _).change
    intro z
    have := of_decide_eq_false (show decide (j z.val+1 ≤ (p z.val).b+1) = false from z.property)
    have := he z.val
    rw [show min (j z.val+1) ((p z.val).b+1) = j z.val by omega]

end MSSC.Chunks
