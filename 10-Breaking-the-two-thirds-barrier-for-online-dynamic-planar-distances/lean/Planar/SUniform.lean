module
public import Planar.SInstances

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit Target
open scoped Classical
variable {D E W : Nat}

structure WriteAt (D E W : Nat) where
  a : Problem D E
  r : Assignment W a

namespace WriteAt

def ctx (D E W) : Ctx (WriteAt D E W) :=
  ⟨fun i => i.a.n,fun i => args i.r.old.data i.r.e.val i.r.v⟩

theorem replace (D E) (q : 50 ≤ W) :
    (ctx D E W).Replacing (a:=WriteAt.a) WriteAt.r := by
  let G := ctx D E W
  have s : G.Sized WriteAt.a := G.count_size
  have m : G.Count (fun i => i.a.m) := s.total.mono (fun _ => Nat.le_add_right ..)
  have e : G.Count (fun i => i.r.e.val) := m.mono (fun i => Nat.le_of_lt i.r.e.isLt)
  have v : G.Count (fun i => i.r.v) := (G.count_size.pow E).mono (fun i => i.r.legal)
  exact ⟨⟨s,q,G.here.left⟩,⟨G.here.right.left,e⟩,⟨G.here.right.right,v⟩⟩

theorem pay {a : Problem D E} {r : Assignment W a} (c t : Nat)
    (h : t ≤ c*(r.work+1)) :
    t + c*r.next.credit ≤ c*(r.bill+1) + c*r.old.credit := by
  refine Nat.le_trans (Nat.add_le_add_right h _) ?_
  rw [←Nat.mul_add,←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by have := r.amortized;omega)

theorem write (D E) (q : 50 ≤ W) :
    ∃ c e r s, ∀ (a : Problem D E) (u : Assignment W a), ∃ t,
      Run c (args u.old.data u.e.val u.v) u.next.data t ∧
      t ≤ lg r a.n * a.z^17 ∧ t + lg e a.n*u.next.credit ≤ lg s a.n*a.z^15 + lg e a.n*u.old.credit := by
  let G := ctx D E W
  have b := replace D E q
  have m := b.serving.size.unit
  obtain ⟨c,e,h⟩ := b.run
  obtain ⟨r,l⟩ := m.trim (m.plusOne b.work)
  obtain ⟨s,g⟩ := m.trim (m.plusOne b.bill)
  refine ⟨c,e,e+r,e+s,fun a u => ?_⟩
  let i : WriteAt D E W := ⟨a,u⟩
  obtain ⟨t,x,y⟩ := h i
  have p : t ≤ lg e a.n*(u.work+1) := y
  refine ⟨t,x,?_,Nat.le_trans (pay (r:=u) _ _ p) (Nat.add_le_add_right ?_ _)⟩
  · rw [←lg_add,Nat.mul_assoc]
    exact Nat.le_trans p (Nat.mul_le_mul_left _ (l i))
  rw [←lg_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (g i)

end WriteAt

structure Uniform (D E W : Nat) where
  p : Program
  space : Nat
  rate : Nat
  h : Nat
  input : ∀ (a : Problem D E) (w : Weights a.m), a.legal w →
    arena [] (tape a.g w) ((a.n+2)^space)
  store : ∀ (a : Problem D E) (u : Version W a), arena [] u.data ((a.n+2)^space)
  start : ∀ (a : Problem D E) (w : Weights a.m) (l : a.legal w), ∃ t,
    Run p.init (tape a.g w) (a.first W w l).data t ∧ t ≤ (a.n+2)^space
  bank : ∀ (a : Problem D E) (u : Version W a), lg rate a.n * u.credit ≤ lg h a.n * a.z^24
  write : ∀ (a : Problem D E) (u : Assignment W a), ∃ t,
    Run p.change (args u.old.data u.e.val u.v) u.next.data t ∧
    t ≤ lg h a.n * a.z^17 ∧
    t + lg rate a.n*u.next.credit ≤ lg h a.n*a.z^15 + lg rate a.n*u.old.credit
  read : ∀ (a : Problem D E) (u : Version W a) (x y : Fin a.n), ∃ t,
    Run p.ask (args u.data x.val y.val) (nat (encode (a.response u.w x y))) t ∧
    t ≤ lg h a.n * a.z^15

theorem uniform (D E) (q : 50 ≤ W) : Nonempty (Uniform D E W) := by
  obtain ⟨i,hi⟩ := Opening.fits D E
  obtain ⟨j,hj⟩ := StateAt.store D E q
  obtain ⟨p,k,hk⟩ := Opening.start D E q
  obtain ⟨b,hb⟩ := StateAt.bank D E q
  obtain ⟨r,c,u,v,hr⟩ := WriteAt.write D E q
  obtain ⟨s,t,ht⟩ := Visit.read D E q
  let h := c+b+u+v+t
  refine ⟨⟨⟨p,r,s⟩,i+j+k,c,h,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun a w l => (hi a w l).grow (Nat.pow_le_pow_right (by omega) (by omega))
  · exact fun a x => (hj a x).grow (Nat.pow_le_pow_right (by omega) (by omega))
  · intro a w l
    obtain ⟨n,y,z⟩ := hk a w l
    exact ⟨n,y,Nat.le_trans z (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · intro a x
    refine Nat.le_trans (Nat.mul_le_mul_left _ (hb a x)) ?_
    rw [←Nat.mul_assoc,lg_add]
    exact Nat.mul_le_mul_right _ (lg_mono (by unfold h;omega) _)
  · intro a x
    obtain ⟨n,y,z,o⟩ := hr a x
    exact ⟨n,y,Nat.le_trans z (Nat.mul_le_mul_right _ (lg_mono (by unfold h;omega) _)),
      Nat.le_trans o (Nat.add_le_add_right (Nat.mul_le_mul_right _ (lg_mono (by unfold h;omega) _)) _)⟩
  · intro a x y z
    obtain ⟨n,l,m⟩ := ht a x y z
    exact ⟨n,l,Nat.le_trans m (Nat.mul_le_mul_right _ (lg_mono (by unfold h;omega) _))⟩

end Planar.SCPU
