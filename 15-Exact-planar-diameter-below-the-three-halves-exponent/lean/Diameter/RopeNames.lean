module

public import Diameter.DiskRows
public import Diameter.RowOrder
public import Diameter.BlockNames

@[expose] public section

/-!
# Naming a block without spelling out its rows

All comparisons in a sort use the same interval of the cyclic array.
-/

namespace Diameter.Names

open Planar.QCircuit Envelope Strings

variable {X : Type} {b k m u : Nat} {B : Book}
  {v : X → Rope} {f : X → Fin b → Int} {c : Cuts b m}

structure Stored (B : Book) (k : Nat) (v : X → Rope) (f : X → Fin b → Int) : Prop where
  sound : B.Sound
  ok : ∀ x, Rope.Ok B k (v x)
  room : 2*b ≤ 2^k
  left : ∀ x i, (v x).val 0 k i.val = f x i
  right : ∀ x i, (v x).val 0 k (b+i.val) = f x i

def measure (v : X → Rope) (a k : Nat) (x : X) : Meter Rope :=
  let z := (v x).atPos 0 k a
  ⟨(v x).shift (-z.out),z.work+3⟩

def ropeInput (v : X → Rope) (k : Nat) (c : Cuts b m) (i : Fin m) : Input X where
  get x j := ((v x).atPos 0 k (c.col i j).val).add 4
  cmp x y :=
    let a := (c.lo i).val
    let l := measure v a k x
    let r := measure v a k y
    let t := earlier (ropes a k) (c.len i) l.out r.out 0
    ⟨!t.out,l.work+r.work+t.work+3⟩

def cmpRate (b k : Nat) := 2*(4+k)+compareFee b (ropeFee k)+3

theorem compare_more {i j : Nat} (le : i ≤ j) (d : Nat) :
    compareFee i d ≤ compareFee j d := by
  unfold compareFee
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (depth_mono le)) _) _

theorem ropeValid (st : Stored B k v f) (I : Index X u) (i : Fin m) :
    Valid (ropeInput v k c i) I (c.len i) (row c f i) (cmpRate b k) (5+k) := by
  let a := (c.lo i).val
  have sz : a+c.len i ≤ b := by unfold a Cuts.len;have := c.range i;omega
  have md (x : X) : Rope.Ok B k (measure v a k x).out ∧
      (measure v a k x).work ≤ 4+k ∧
      ∀ j, j < c.len i →
        (measure v a k x).out.val 0 k (a+j) = delta (row c f i) x j := by
    obtain ⟨e,w⟩ := Rope.point (st.ok x) 0 a
    refine ⟨(st.ok x).shifted _,by dsimp only [measure];omega,?_⟩
    intro j hj
    simp only [measure,Rope.val_shift,e,delta,row,c.col_first]
    have h := st.left x (c.col i j)
    rw [c.col_num _ hj] at h
    change (v x).val 0 k ((c.lo i).val+j) + -(v x).val 0 k (c.lo i).val = _
    rw [h,st.left];omega
  refine ⟨⟨fun x _ y _ => Lex.total ..,fun _ _ _ _ _ _ => Lex.trans,?_⟩,?_⟩
  · intro x _ y _
    obtain ⟨l,d,p⟩ := md x
    obtain ⟨r,e,q⟩ := md y
    obtain ⟨s,w⟩ := earlier_spec (ropes_ok (base:=a) (n:=c.len i) st.sound l r
      (by have := st.room; omega)) (Nat.zero_le _)
    have eq : Lex (fun (z : Rope) j => z.val 0 k (a+j)) (c.len i) 0
        (measure v a k x).out (measure v a k y).out ↔ Lex (delta (row c f i)) (c.len i) 0 x y := by
      constructor
      · intro le j lo hi same
        rw [←p j hi,←q j hi]
        apply le _ lo hi
        intro t m n
        dsimp only
        rw [p t (by omega),q t (by omega),same _ m n]
      intro le j lo hi same
      dsimp only at same ⊢
      rw [p j hi,q j hi]
      apply le _ lo hi
      intro t m n
      rw [←p t (by omega),←q t (by omega),same _ m n]
    rw [eq] at s
    dsimp only [ropeInput,cmpRate]
    unfold a at *
    have := compare_more (by omega : c.len i ≤ b) (ropeFee k)
    exact ⟨by grind,by omega⟩
  intro x j _
  obtain ⟨e,w⟩ := Rope.point (st.ok x) 0 (c.col i j).val
  exact ⟨e.trans (st.left x _),by simp only [ropeInput,Meter.add_work];omega⟩

end Diameter.Names
