module

public import Convolution.Transform.Height

@[expose] public section
set_option autoImplicit false

/-! A complete transform takes linear work in its area up to
polynomial factors. Its input and output have the same dimensions. -/

namespace MSSC.Shifts.Height

theorem poly : Poly cap depth := (Poly.base _).mono fit

theorem size : Small cap width := (Small.pow2 (Poly.base _)).le room
theorem stride_size : Small cap stride := size.le fun a => by
  rw [← a.eq]
  exact Nat.le_mul_of_pos_left _ a.hp

theorem short : ShortTable cap input :=
  ShortTable.ofBound (Small.pow2 (Poly.base _)) bound

theorem short_out : ShortTable cap answer := by
  apply ShortTable.ofBound ((Small.pow2 poly).mul (Small.pow2 (Poly.base _)))
  exact fun a => array_bound fun k _ z _ =>
    transform_bound (fun i _ t => a.bound (i,t)) k z

def D : Known cap data depth := (Fast.id _).fst.nat poly
def W : Known cap data width := (Fast.id _).snd.fst.see size
def S : Known cap data stride := (Fast.id _).snd.snd.fst.see stride_size
def F : Fast cap data input := (Fast.id _).snd.snd.snd
def H : Known cap data h := Known.power2 D.fast poly

def roots (j : Nat) :
    Work (fun p : Positive depth => p.val.cap) (fun p => p.val.data)
        (fun p => (p.val.child j).data) (fun p => p.val.steps) := by
  let A := Positive depth
  let v := fun p : A => p.val
  let L := fun p : A => grid (2^(p.val.depth-1)) p.val.width
  have d := (D.pull v).sub (.nat _ 1)
  have r := Known.power2 d.fast ((poly.reindex v).mono fun _ => Nat.sub_le ..)
  have w := W.pull v
  have z := (short_grid r.small w.small).arg (fun p => p.val.data)
  have i := ((Known.nat _ 2).mul z.fst).add (.nat _ j)
  have b := ((F.pull v).member L).read ((short.pull v).pull Sigma.fst) (i.pair z.snd)
  have g := materialize (f := fun p i t => p.val.input (2*i+j,t)) r w
    (fun _ => Nat.pow_pos (by decide)) (fun p => p.val.pos) b
  have e (p : A) : 2^(p.val.depth-1)*p.val.width ≤ p.val.steps :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have p := (d.fast.work _).both ((w.fast.work _).both
    ((((Known.nat _ 2).mul (S.pull v)).fast.work _).both (g.weaken e)))
  exact p.change fun a => by simp only [data,v,child,a.property,↓reduceDIte]

def leaves :
    Work (fun p : Bottom depth => p.val.cap) (fun p => p.val.data)
      (fun p => p.val.answer) (fun p => p.val.steps) := by
  let v := fun p : Bottom depth => p.val
  have a := H.pull v
  have w := W.pull v
  let L := fun p : Bottom depth => grid p.val.h p.val.width
  have z := (short_grid a.small w.small).arg (fun p => p.val.data)
  apply materialize a w (fun p => p.val.hp) (fun p => p.val.pos)
  apply (((F.pull v).member L).read ((short.pull v).pull Sigma.fst)
    ((Known.nat _ 0).pair z.snd)).change
  exact fun o => o.1.val.singleton o.1.property _ _ (mem_grid.mp o.2.property).2

def combine_work :
    Work (fun p : Positive depth => p.val.cap)
      (fun p => (p.val.data, (List.range 2).map (fun j => (p.val.child j).answer)))
      (fun p => p.val.answer) (fun p => p.val.steps) := by
  let v := fun p : Positive depth => p.val
  let Y := fun p : Positive depth => fun j => (p.val.child j).answer
  let V := fun p => (List.range 2).map (Y p)
  let X := fun p => ((v p).data,V p)
  let L := fun p => grid (v p).h (v p).width
  have w := (W.pull v).attach V
  have a := (H.pull v).attach V
  have d := ((D.pull v).attach V).sub (.nat _ 1)
  have r := Known.power2 d.fast ((poly.reindex v).mono fun _ => Nat.sub_le ..)
  have z := (short_grid a.small w.small).arg X
  have k := z.fst.mod (r.member L) (fun _ => Nat.pow_pos (by decide))
  have u := (z.snd.add (z.fst.mul (((S.pull v).attach V).member L))).mod (w.member L)
    (fun o => o.1.val.pos)
  have ch (j : Nat) (hj : j<2) := (Fast.child 2 j Y hj _ (F.pull v)).member L
  have sz (j : Nat) : ShortTable (fun p => (v p).cap) (fun p => Y p j) := by
    have h := short_out.pull (fun p => (v p).child j)
    simp only [child_cap] at h
    exact h
  have c := (ch 0 (by decide)).read ((sz 0).pull Sigma.fst) (k.pair z.snd)
  have e := (ch 1 (by decide)).read ((sz 1).pull Sigma.fst) (k.pair u)
  apply materialize a w (fun p => p.val.hp) (fun p => p.val.pos)
  exact (c.iadd e).change fun o =>
    o.1.val.combine o.1.property _ _ (mem_grid.mp o.2.property).2

def cost : Work cap data answer steps := by
  apply Work.regular 2 child poly D.fast
  · exact fun a => Nat.mul_pos a.hp a.pos
  · intro a hd j _
    exact ⟨a.child_cap j, by simp [child,hd]; omega⟩
  · exact level
  · exact fun j _ => roots j
  · exact combine_work
  · exact leaves

end MSSC.Shifts.Height
