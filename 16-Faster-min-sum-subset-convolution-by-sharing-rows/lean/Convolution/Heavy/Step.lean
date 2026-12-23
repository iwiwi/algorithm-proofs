module

public import Convolution.Heavy.Parts

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Solving a digit and refreshing the active rows. A digit with many
ties may have a very small summary even for exponentially long rows. -/

namespace MSSC.Heavy

def Digit.step (q : Digit) (r : Rows) := (q.best r,q.next r)

theorem sumPieces (q : Digit) (r : Rows) :
    mass (cube q.n) (fun s => piecePrice q (r s)) =
      2^q.n * (lanes q.n * q.w) + volume q.n r * lanes q.n := by
  simp only [piecePrice,mass_add,mass_const,length_cube,mass_mul_right,volume]

namespace Active

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Digit} {r : I → Rows}

theorem smallThin (h : Active n x q r) :
    Small n (fun i => volume (q i).n ((q i).thin (r i))) := by
  have s := Small.ofWithin h.data.count h.data.wid.small
  have u : Small n (fun i => (q i).discard (r i)) :=
    h.small.le fun _ => Digit.discard_bound ..
  exact (((Small.const 16).mul u).add ((Small.pow2 h.data.poly).mul
    (s.add (.const 5)))).le fun _ => Digit.thin_volume (h.full _)

theorem pieceCost (h : Active n x q r) :
    Within n (fun i => mass (cube (q i).n) (fun s => piecePrice (q i) ((q i).thin (r i) s)))
      (fee q r) := by
  have hp : Within n (fun i => 2^(q i).n * ((q i).w * lanes (q i).n)) (fee q r) := by
    apply Within.trans _ (h.data.shelf.once.trans h.baseFee)
    apply Within.by_le
    intro i; rw [h.data.wide]; exact cube_width _
  have g : Within n (fun i => (poolOf q i).length+5) (width q) :=
    h.data.count.add ((Poly.const 5).within _)
  have ht : Within n (fun i => 2^(q i).n*((poolOf q i).length+5)*lanes (q i).n)
      (fee q r) := by
    let c i := 2^(q i).n * lanes (q i).n
    have t := (Within.refl n c).product g
      (fun _ => Nat.mul_pos (Nat.pow_pos (by decide)) (lanes_pos _)) h.data.pos
    apply Within.trans _ hp
    apply Within.trans _ (t.trans (.by_le fun i => Nat.le_of_eq (by unfold c width; ac_rfl)))
    exact .by_le fun _ => Nat.le_of_eq (Nat.mul_right_comm ..)
  have hd : Within n (fun i => (q i).discard (r i) * lanes (q i).n) (fee q r) :=
    .by_le fun _ => Nat.le_add_left ..
  apply (hp.add ((hd.factor (.const 16)).add ht)).mono
  intro i
  rw [sumPieces,Nat.mul_comm (lanes _)]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Digit.thin_volume (h.full i)))
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_of_eq ((Nat.mul_assoc ..).trans (Nat.mul_comm ..))) _

def compute (h : Active n x q r) :
    Act n (speed q) x (fun i => (q i).best (r i)) (fee q r) := by
  let t i := (q i).thin (r i)
  let y i := (x i,t i)
  have u : Active n y q t :=
    ⟨h.data.attach _,(Fast.id _).snd,fun _ => Digit.thin_full (h.full _),h.smallThin⟩
  have v : Act n (speed q) y (fun i => (q i).best (t i)) (fee q r) := by
    refine u.data.fillVar (f:=fun i s => leastAt (q i) (t i s))
      (t:=fun i s => piecePrice (q i) (t i s)) h.baseFee h.pieceCost ?_ u.row.grouped
    intro i s hs
    have e := Digit.best_bound (u.full i) s
    rwa [Digit.best,support_on _ hs] at e
  exact (h.thin.save v).change fun _ => Digit.thin_exact (h.full _)

def step (h : Active n x q r) :
    Act n (speed q) x (fun i => (q i).step (r i)) (fee q r) := by
  let z i := (q i).best (r i)
  have p := (Fast.id (n:=n) (fun i => (x i,z i))).snd
  exact h.compute.save ((p.act _ _).both ((h.attach z).next p))

end Active
end MSSC.Heavy
