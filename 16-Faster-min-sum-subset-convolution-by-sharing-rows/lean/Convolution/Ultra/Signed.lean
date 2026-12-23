module

public import Convolution.Ultra.Pad

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Raw signed arrays to padded data, charged digit conversion and
loop, signed recovery, and writing the flat result. No restriction on
the length of the precision header is used. -/

namespace MSSC.Ultra

open Heavy Wide

abbrev initialData {I : Type} (p : I → Input) := fun i => root (p i)
abbrev depthOf {I : Type} (p : I → Input) := fun i => height (p i).n
abbrev widths {I : Type} (p : I → Input) := fun i => chunk (p i).n ((p i).b+1)
abbrev budget {I : Type} (p : I → Input) := fun i => scanBudget (p i).n (p i).b

structure Signed {I A : Type} [Model A] (n : I → Nat) (x : I → A) (p : I → Input) where
  get : Fast n x (fun i => (p i).data)
  dim : Poly n (Chunks.dim p)
  wide : Credit n (Chunks.dim p) (widths p)

namespace Signed

variable {A B I : Type} [Model A] [Model B] {n : I → Nat} {x : I → A}
    {p : I → Input} {f : I → Table}

def attach (h : Signed n x p) (y : I → B) : Signed n (fun i => (x i,y i)) p :=
  ⟨h.get.attach _,h.dim,h.wide⟩

def dimension (h : Signed n x p) : Param n x (Chunks.dim p) := ⟨h.get.fst,h.dim⟩

def depth (h : Signed n x p) : Param n x (depthOf p) := (Param.const _ 3).mul h.dimension

def unit (h : Signed n x p) :
    Long n (Chunks.width p) x (fun i => (widths p i:Int)) := by
  have k := (takeNat h.get.snd.fst).add (.lit _ 1)
  have a := (k.div h.depth.pow2.cast).add (.lit _ 1)
  simpa only [widths,chunk,depthOf,Int.natCast_ediv,Int.natCast_add,Int.natCast_one] using! a

def tree (h : Signed n x p) (v : Fast n x (widths p)) :
    DigitTree n x (initialData p) (depthOf p) (widths p) :=
  ⟨h.dimension,h.depth,v,fun _ => Nat.succ_pos _,fun _ => rfl⟩

theorem once (_h : Signed n x p) : Within n (Chunks.width p) (budget p) :=
  .by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem units (_h : Signed n x p) : Within n (widths p) (Chunks.width p) :=
  ((Within.refl _ _).add ((Poly.const 1).within _)).mono
    fun i => Nat.add_le_add_right (Nat.div_le_self ((p i).b+1) _) 1

theorem padCost (h : Signed n x p) :
    Within n (fun i => length (p i).n ((p i).b+1)) (Chunks.width p) := by
  have r := h.wide.square.trans h.units
  apply ((Within.refl _ _).add r).mono
  intro i
  let d := (p i).n
  have u : 2^height d ≤ (Pivot.amount d + 2)^2*(1+1) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < 1+1 by decide))
    apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2)
    unfold Pivot.amount height
    rw [Nat.pow_mul,Nat.pow_right_comm 4]
    exact Nat.pow_le_pow_left (by decide) _
  unfold length chunk
  rw [Nat.mul_comm,Nat.succ_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) u

theorem fee (h : Signed n x p) : Within n (traffic (initialData p)) (budget p) :=
  (Within.refl n (fun i => 2^(p i).n)).product h.padCost
    (fun _ => Nat.pow_pos (by decide)) (fun _ => Nat.succ_pos _)

def raise (h : Signed n x p) (hf : Fast n x f) (hb : ∀ i s, (f i s).natAbs < 2^(p i).b) :
    Work n x (fun i => bias (p i).n (p i).b (f i)) (budget p) := by
  let l i := cube (p i).n
  have a := (hf.member l).get ((ShortRows.cube h.dim).arg x)
  have c : Within n (fun i => (p i).b) (Chunks.width p) := .by_le fun _ => Nat.le_succ _
  have g := Long.read a (fun z => Nat.le_of_lt (hb z.1 _)) (c.reindex Sigma.fst)
  exact Long.fill h.dimension (fun _ => Nat.succ_pos _) (.refl _ _)
    (g.add ((Long.radix (h.get.snd.fst.work _) c).member l))

def load (h : Signed n x p) :
    Work n x (fun i => (root (p i)).data) (budget p) := by
  have a := h.raise h.get.snd.snd.fst fun i => (p i).smallF
  have b := h.raise h.get.snd.snd.snd fun i => (p i).smallG
  have k : Work n x (width (initialData p)) (budget p) := by
    apply ((h.unit.mul h.depth.pow2.cast).toNat.budget h.once).change
    intro i; rw [← Int.natCast_mul,Int.toNat_natCast,Nat.mul_comm]; rfl
  exact (h.dimension.fast.work _).both (k.both (a.both b))

def states (h : Signed n x p) :
    Work n x (fun i => (p i).state ((p i).b+1)) (budget p) := by
  let v i := ((root (p i)).data,widths p i)
  have g := (Fast.id (n:=n) (fun i => (x i,v i))).snd
  have t := (h.attach v).tree g.snd
  have z := solve t (fun _ => Nat.le_refl _) h.wide g.fst
  have w := (h.unit.toNat.change fun _ => Int.toNat_natCast _).budget h.once
  exact ((h.load.both w).save (z.budget h.fee)).change fun _ => root_value _

def solve (h : Signed n x p) :
    Work n x (fun i => encode (p i).n (p i).solve) (budget p) := by
  let v i := (p i).state ((p i).b+1)
  let l i := cube (p i).n
  let y i := (x i,v i)
  have u := h.attach v
  have a := ((Fast.id (n:=n) y).snd.member l).get ((ShortRows.cube h.dim).arg y)
  have e := Long.read a (fun z => Input.state_bound (p z.1) _ (Nat.le_refl _) _)
    ((Wide.Source.bound n p 2).reindex Sigma.fst)
  have g := (Long.lit y 2).shl (u.get.snd.fst.work _)
    (Within.by_le (b:=Chunks.width p) fun _ => Nat.le_succ _)
  have z : Work n y (fun i => (p i).solve) (budget p) :=
    Long.fill u.dimension (fun _ => Nat.succ_pos _) (.refl _ _) (e.sub (g.member l))
  apply h.states.save
  apply z.save
  exact ((u.dimension.attach _).write (Fast.id _).snd).weaken
    (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Signed

/-- The program below is independent of the parameter used to
bound its costs. The parameter and the estimates occur only in proofs. -/
def onFamily {I : Type} (p : I → Input) (n : I → Nat)
    (hd : Poly n (Chunks.dim p)) (hw : Credit n (Chunks.dim p) (widths p)) :
    Work n (fun i => (p i).raw) (fun i => encode (p i).n (p i).solve) (budget p) := by
  have a : Signed n (fun i => (p i).data) p := ⟨Fast.id _,hd,hw⟩
  exact ((Wide.scanTables.pull p).rebase hd).thenDo a.solve

/-- An accounting witness. Only the original input is passed to the program. -/
structure Ticket where
  p : Input
  z : Nat
  dim : p.n ≤ z
  cost : ∃ e, Instance.Cost e ∧
    (Pivot.amount p.n+2)^e * (1+1) ≤ (z+2)*(chunk p.n (p.b+1)+1)

def program : Work Ticket.z (fun i => i.p.raw)
    (fun i => encode i.p.n i.p.solve) (budget Ticket.p) :=
  onFamily Ticket.p _ ((Poly.base _).mono Ticket.dim)
    ⟨fun _ => Nat.succ_pos _,Ticket.cost⟩

end MSSC.Ultra
