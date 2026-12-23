module

public import Convolution.Digits.Pad

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The long-precision branch on signed arrays. Its polynomial
parameter includes the bit length of the precision itself. -/

namespace MSSC.Heavy

open Wide

abbrev roots {I : Type} (p : I → Input) := fun i => start (p i)
abbrev levels {I : Type} (p : I → Input) := fun i => depth (p i).n ((p i).b+1)
abbrev units {I : Type} (p : I → Input) := fun i => ((p i).b+1)*peakRate (p i).n

structure Big {I A : Type} [Model A] (n : I → Nat) (x : I → A) (p : I → Input) where
  get : Fast n x (fun i => (p i).data)
  dim : Poly n (Chunks.dim p)
  small : Small n (Chunks.width p)
  high : ∀ i, 2^((p i).n/3) ≤ (p i).b+1

namespace Big

variable {A B I : Type} [Model A] [Model B] {n : I → Nat} {x : I → A}
    {p : I → Input} {f : I → Table}

def attach (h : Big n x p) (y : I → B) : Big n (fun i => (x i,y i)) p :=
  ⟨h.get.attach _,h.dim,h.small,h.high⟩

def dimension (h : Big n x p) : Param n x (Chunks.dim p) := ⟨h.get.fst,h.dim⟩

def bits (h : Big n x p) : Known n x (fun i => (p i).b) :=
  ⟨h.get.snd.fst,h.small.le fun _ => Nat.le_succ _⟩

def tree (h : Big n x p) : Tree n x (roots p) (levels p) := by
  have v := (h.dimension.div 9).pow2
  have e := ((h.bits.add (.nat _ 1)).div (v.mul v)).add (.nat _ 1)
  exact ⟨h.dimension,e.bitSize,fun _ => rfl⟩

theorem io (_h : Big n x p) :
    Within n (fun i => 2^(p i).n*((p i).b+1)) (units p) := by
  apply Within.by_le
  intro i
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (cube_peak _)

theorem fee (h : Big n x p) : Within n (base (roots p)) (units p) := by
  apply ((Within.refl _ _).factor (.const 8)).mono
  intro i
  unfold base roots budget units
  rw [Nat.mul_comm _ 8,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (padding (h.high _))

def raise (h : Big n x p) (hf : Fast n x f) (hb : ∀ i s, (f i s).natAbs < 2^(p i).b) :
    Work n x (fun i => bias (p i).n (p i).b (f i)) (units p) := by
  let l i := cube (p i).n
  have a := (hf.member l).get ((ShortRows.cube h.dim).arg x)
  have c : Within n (fun i => (p i).b) (Chunks.width p) := .by_le fun _ => Nat.le_succ _
  have g := Long.read a (fun z => Nat.le_of_lt (hb z.1 _)) (c.reindex Sigma.fst)
  exact Long.fill h.dimension (fun _ => Nat.succ_pos _) h.io
    (g.add ((Long.power h.bits c).member l))

def load (h : Big n x p) :
    Work n x (fun i => (start (p i)).data) (units p) := by
  have a := h.raise h.get.snd.snd.fst fun i => (p i).smallF
  have b := h.raise h.get.snd.snd.snd fun i => (p i).smallG
  exact (h.dimension.fast.work _).both ((h.tree.length.fast.work _).both (a.both b))

def states (h : Big n x p) :
    Act n (Chunks.speed p) x (fun i => (p i).state ((p i).b+1)) (units p) := by
  have z := (h.tree.attach (fun i => (start (p i)).data)).solve
    (fun i => enough_slots (h.high i)) (Fast.id _).snd
  exact (h.load.saveAct (z.budget h.fee)).change fun _ => root_value _

def solve (h : Big n x p) :
    Act n (Chunks.speed p) x (fun i => encode (p i).n (p i).solve) (units p) := by
  let v i := (p i).state ((p i).b+1)
  let l i := cube (p i).n
  let y i := (x i,v i)
  have u := h.attach v
  have a := ((Fast.id (n:=n) y).snd.member l).get ((ShortRows.cube h.dim).arg y)
  have e := Long.read a (fun z => Input.state_bound (p z.1) _ (Nat.le_refl _) _)
    ((Wide.Source.bound n p 2).reindex Sigma.fst)
  have g := (Long.lit y 2).up u.bits (Within.by_le (b:=Chunks.width p) fun _ => Nat.le_succ _)
  have z : Work n y (fun i => (p i).solve) (units p) :=
    Long.fill u.dimension (fun _ => Nat.succ_pos _) u.io (e.sub (g.member l))
  apply h.states.saveLocal
  apply z.save
  exact ((u.dimension.attach _).write (Fast.id _).snd).budget
    (loop_linear (fun _ => Nat.succ_pos _) h.io)

end Big
end MSSC.Heavy
