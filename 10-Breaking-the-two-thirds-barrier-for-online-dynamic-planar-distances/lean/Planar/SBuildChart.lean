module
public import Planar.SShift

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit
open scoped Classical
variable {I : Type} {G : Ctx I} {a : I → Profile} {t : ∀ i, (a i).Offset}
   {z : I → Nat} {k : Nat}

theorem Basis.empty (b : G.Basis a) : G.Check (fun i => (a i).L = []) := by
  apply b.sites.list.empty.check
  intro i;generalize (a i).L = l;cases l <;> simp

theorem Basis.depth (b : G.Basis a) : G.Idx (fun i => (a i).depth) := b.n.log2.increment
theorem Basis.short (b : G.Basis a) : G.Small (fun i => (a i).depth) :=
  b.n.2.log.add (Small.const G 1)

namespace Divide
def branch {a : I → Profile} (t : ∀ i, (a i).Offset) (nz : ∀ i, (a i).L ≠ [])
    (s : Slot (fun i => (a i).depth) (fun i => (a i).n)) :=
  (a s.i).split (t s.i) (nz s.i) s.a s.z s.k

def chart {a : I → Profile} (t : ∀ i, (a i).Offset) (nz : ∀ i, (a i).L ≠ [])
    (s : Slot (fun i => (a i).depth) (fun i => (a i).n)) :=
  (a s.i).tree (t s.i) (nz s.i) s.k s.a s.z

theorem draw (b : G.Shifted a t) (nz : ∀ i, (a i).L ≠ []) :
    (ctx G (fun i => (a i).depth) (fun i => (a i).n)).Paid
      (chart (a:=a) t nz) (fun s => (a s.i).bill (t s.i) s.a s.z s.k) := by
  let n i := (a i).n
  let d i := (a i).depth
  let K := ctx G d n
  have r := read b.basis.depth.2 b.basis.n.2
  have p := b.pull (access G d n)
  have h : K.Paid (fun s => bit (branch (a:=a) t nz s)) (fun s => (a s.i).b) :=
    p.split (fun s => nz s.i) r.a r.z r.k
  apply fork h (fun s => left s.val) (fun s => right s.val)
    (((r.left.pair r.right).use Subtype.val).paid _) _ _ (fun _ => ⟨rfl,rfl⟩)
    (fun q => (a q.val.i).step_bound _ _ _ _ (nz _) (b.fits _) q.val.high q.property)
    (fun s => (a s.i).room ..)
  · refine (((p.best (fun s => nz s.i) r.a).pair (K.null.paid _)).use Subtype.val).same ?_
    intro j;exact ((a j.val.i).exit _ (nz _) _ _ _ j.property).symm
  · let U := K.on (fun s => branch (a:=a) t nz s = true)
    let T := U.extend (fun j => pair (chart (a:=a) t nz (left j.val)) (chart (a:=a) t nz (right j.val)))
    refine ((T.null.pair T.here.right).paid _).same ?_
    intro j;exact ((a j.val.i).proceed _ (nz _) _ _ _ j.property).symm

end Divide

theorem UnitSize.plusOne {x} (_d : G.UnitSize z) (q : G.Bound x (fun i => z i^k)) :
    G.Bound (fun i => x i+1) (fun i => z i^k) :=
  q.add (Bound.constant (Small.const _ 1))

theorem Basis.setup (b : G.Basis a) (d : G.UnitSize z)
    (m : G.Bound (fun i => (a i).n) (fun i => z i^k))
    (l : G.Bound (fun i => (a i).b) (fun i => z i^2)) :
    G.Paid (fun i => (a i).cache) (fun i => z i^(k+2+2)) :=
  b.cache.weaken (d.mul (d.plusOne (d.mul (d.plusOne m) l)) l)

theorem Shifted.tree (b : G.Shifted a t) (nz : ∀ i, (a i).L ≠ []) (d : G.UnitSize z)
    (l : G.Bound (fun i => (a i).b) (fun i => z i^2)) :
    G.Paid (fun i => (a i).tree (t i) (nz i) (a i).depth 0 (a i).n)
      (fun i => z i^6) := by
  have h := (Divide.draw b nz).pull (Divide.beginHere b.basis.depth b.basis.n)
  have y := d.mul (d.plusOne (d.mul l l)) (d.plusOne l)
  apply Paid.weaken _ y
  apply h.product ((Small.const G 1).add ((Small.const G 2).mul b.basis.short))
  intro i
  simp only [Divide.start,Profile.bill]
  have k := (a i).paid (t i) 0 (a i).n
  have q := Nat.mul_le_mul_left (2*(a i).depth) k
  apply Nat.le_trans (Nat.mul_le_mul_right ((a i).b+1) (Nat.add_le_add_left q 1))
  rw [Nat.mul_add (1+2*(a i).depth) _ 1,Nat.mul_one,←Nat.mul_assoc (1+2*(a i).depth)]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega

theorem Shifted.chart (b : G.Shifted a t) (d : G.UnitSize z)
    (l : G.Bound (fun i => (a i).b) (fun i => z i^2)) :
    G.Paid (fun i => (a i).chart (t i)) (fun i => z i^6) := by
  apply b.basis.empty.branch
  · refine ((G.null.use Subtype.val).paid _).same ?_
    intro i;simp [Profile.chart,i.property]
  · have r := Access.use G (Subtype.val : {i // (a i).L ≠ []} → I)
    refine ((b.pull r).tree (fun j => j.property) (d.pull r) (l.pull r)).same ?_
    intro j;rw [Profile.chart,dite_eq_left j.property]

end Planar.SCPU.Ctx
