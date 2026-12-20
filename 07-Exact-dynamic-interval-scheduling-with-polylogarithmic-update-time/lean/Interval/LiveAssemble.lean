module

public import Interval.LiveSources

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


def assemble : Plan τ → Input τ → Built τ
  | .page cmd, s => ⟨takePage s cmd,1⟩
  | .node k l r, s =>
    let u := frontPart k s
    let v := backPart k s
    let i := assemble l u.part
    let j := assemble r v.part
    let top := fuse k i.out j.out
    ⟨top.out,1+u.steps+v.steps+top.steps+i.steps+j.steps⟩

variable {X : Times τ} {a b i j r n : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {F M : Picture} {s : Input τ} {t : Table τ} {u : Rope τ} {plan : Plan τ}

theorem ht_bill (showU : Shows X F a b u) (size : runs u ≤ 8*(n+r+2)) :
    u.height ≤ 4*logBill n r := by
  have manyU := many showU
  have ub : n+r+2 < 2^((n+r+2).log2+1) := Nat.lt_log2_self
  have limit : 2^(u.height/2) < 2^((n+r+2).log2+1+3) := by
    rw [Nat.pow_add]
    have : 2^3 = 8 := by decide
    rw [this]
    omega
  have : u.height/2 < (n+r+2).log2+1+3 := by
    exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge
      (Nat.pow_le_pow_right (by decide) le) limit
  unfold logBill
  omega

theorem Source.budget (h : Source X p f F M a b s) (n : Nat) :
    s.ht ≤ 12*logBill n s.size := by
  have := ht_bill (n:=n) (r:=s.size) h.mask.valid (by unfold Input.size cells; omega)
  have := ht_bill (n:=n) (r:=s.size) h.full.valid (by unfold Input.size cells; omega)
  have := ht_bill (n:=n) (r:=s.size) h.base.valid (by unfold Input.size cells; omega)
  unfold Input.ht ht
  omega

theorem Sheet.budget (h : Sheet X p f A a b t) (size : cells t ≤ 8*(n+r+2)) :
    ht t ≤ 8*logBill n r := by
  obtain ⟨_,v,_⟩ := h.mask
  unfold cells at size
  have := ht_bill (n:=n) (r:=r) v.valid (by omega)
  have := ht_bill (n:=n) (r:=r) h.full.valid (by omega)
  unfold ht
  omega

structure Applied (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (a b n r : Nat) (v : Built τ) : Prop where
  result : Sheet X p f A a b v.out
  cells : Live.cells v.out + 5 ≤ r + 5*n
  charged : ∃ w, Bulk n r w ∧ v.steps ≤ 2048*w

theorem Divides.assemble_ok (d : Divides X p f A F M a b n plan)
    (ord : Sorted p) (src : Source X p f F M a b s) :
    Applied X p f A a b n s.size (assemble plan s) := by
  induction d generalizing s with
  | page h perm =>
    refine ⟨src.finish ord h perm,?_,1,.one _,by simp [assemble]⟩
    simp only [assemble]
    exact Nat.add_le_add_right (take_size _ _) _
  | @node a b i j k l r low li ri dl dr il ir =>
    obtain ⟨ip,ak⟩ := dl.pos
    obtain ⟨jp,kb⟩ := dr.pos
    obtain ⟨ls,cs⟩ := src.left low ak kb
    obtain ⟨rs,ct⟩ := src.right low ak kb
    obtain ⟨lt,lc,x,lbulk,ltime⟩ := il ls
    obtain ⟨rt,rc,y,rbulk,rtime⟩ := ir rs
    have sum := split_size s k
    obtain ⟨ok,num,steps⟩ := fuse_ok low lt rt
    refine ⟨ok,?_,_,.join lbulk rbulk li ri sum,?_⟩
    · simp only [assemble]; omega
    · have := lt.budget (n:=i+j) (r:=s.size) (by omega)
      have := rt.budget (n:=i+j) (r:=s.size) (by omega)
      have := src.budget (i+j)
      have pos : 2 ≤ logBill (i+j) s.size := by unfold logBill; omega
      simp only [assemble]
      omega

end Interval.Live
