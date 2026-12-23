module

public import Diameter.AnchorOrder

@[expose] public section

/-!
# Metered row order built from persistent strings
-/

namespace Diameter.Cuts

open Planar.QCircuit Envelope Names

variable {X : Type} {b m k : Nat} {B : Book} {v : X → Rope}
  {f : X → Fin b → Int} (c : Cuts b m) (i : Fin m)

def endpointKey (v : X → Rope) (k : Nat) (x : X) : Meter OrderKey :=
  let l := (v x).atPos 0 k (c.lo i).val
  let r := (v x).atPos 0 k (c.hi i).val
  ⟨⟨r.out-l.out,(v x).shift (-r.out),0⟩,l.work+r.work+6⟩

def precedes (v : X → Rope) (k : Nat) (x y : X) :=
  let l := c.endpointKey i v k x
  let r := c.endpointKey i v k y
  (OrderKey.before (c.stop i) k (c.rest i) l.out r.out).add (l.work+r.work+1)

theorem endpointSpec (st : Stored B k v f) (x : X) :
    let z := c.endpointKey i v k x
    z.out.slope = c.rise i f x ∧ Rope.Ok B k z.out.normalized ∧
    z.work ≤ 8+2*k ∧ ∀ j, j < c.rest i →
      OrderKey.normVal (c.stop i) k z.out j = c.offsetRow i f x j := by
  obtain ⟨e,t⟩ := Rope.point (st.ok x) 0 (c.lo i).val
  obtain ⟨r,w⟩ := Rope.point (st.ok x) 0 (c.hi i).val
  rw [st.left] at e r
  dsimp only [endpointKey,OrderKey.normVal]
  rw [e,r]
  refine ⟨rfl,(st.ok x).shifted _,by omega,?_⟩
  intro j u
  rw [Rope.val_shift,Frame.column_value i st x _ u,offsetRow,Int.sub_eq_add_neg]

def compareCost (b k : Nat) := (8+2*k)+(8+2*k)+1+OrderKey.fee k b

theorem compareSpec (st : Stored B k v f) (xs : List X) :
    Sort.Ordered (c.precedes i v k) (c.order i f) xs (compareCost b k) where
  total x _ y _ := Order.total ..
  trans _ _ _ _ _ _ := Order.trans
  correct x _ y _ := by
    let K := c.endpointKey i v k
    obtain ⟨sx,ox,wx,l⟩ := c.endpointSpec i st x
    obtain ⟨sy,oy,wy,r⟩ := c.endpointSpec i st y
    have valid (z : OrderKey) (m : z ∈ [(K x).out,(K y).out]) :
        Rope.Ok B k z.normalized := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with e|e
      · exact e ▸ ox
      exact e ▸ oy
    have bound : c.stop i+c.rest i ≤ 2^k := by
      have := c.extents i;have := st.room;omega
    obtain ⟨ans,cost⟩ := (OrderKey.ordered st.sound bound valid).correct
      (K x).out (by simp) (K y).out (by simp)
    have h : Lex (OrderKey.normVal (c.stop i) k) (c.rest i) 0 (K y).out (K x).out ↔
        Lex (c.offsetRow i f) (c.rest i) 0 y x := by
      unfold K
      constructor
      · intro v j lo hi same
        rw [←l j hi,←r j hi]
        exact v j lo hi fun t a b => by rw [l t (by omega),r t (by omega),same _ a b]
      intro v j lo hi same
      rw [l j hi,r j hi]
      exact v j lo hi fun t a b => by rw [←l t (by omega),←r t (by omega),same _ a b]
    rw [Order,h] at ans
    unfold K at *
    rw [sx,sy] at ans
    refine ⟨ans,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add wx wy) _) ?_⟩
    exact Nat.le_trans cost (Nat.add_le_add_left
      (compare_more (Nat.sub_le b (c.len i)) _) _)

def sortRate (n b k : Nat) := Sort.budget (compareCost b k) (depth n)+2

theorem sort_spec (st : Stored B k v f) (xs : List X) :
    let t := Sort.order (c.precedes i v k) xs
    t.out.Perm xs ∧ t.out.Pairwise (c.order i f) ∧ t.work ≤ 2+sortRate xs.length b k*xs.length :=
  Sort.order_spec (c.compareSpec i st xs)

end Diameter.Cuts
