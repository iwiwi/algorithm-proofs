module

public import Convolution.Pivot.Walk

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Explicit lists of m coefficients. Small here means polynomial
bit size in the parameter of the selection pass. -/

namespace MSSC.Pivot

def keyRow (m : Nat) (t : Nat × Vec) := (t.1,row m t.2)
def keys (m : Nat) (b : Basis) := b.map (keyRow m)

variable {I A : Type} [Model A] {n m k : I → Nat} {x : I → A} {v : I → Vec} {b : I → Basis}

theorem small_row (hm : Poly n m) (hk : Small n k) (hv : ∀ i, bounded (m i) (k i) (v i)) :
    Small n (fun i => row (m i) (v i)) := by
  apply Small.list
  · simpa only [row,List.length_map,List.length_range] using hm
  · apply ShortRows.image (xs:=fun i => List.range (m i)) (f:=v)
    exact Small.int ((hk.reindex Sigma.fst).le fun p => hv p.1 _ (List.mem_range.mp p.2.property))

theorem small_limit (hm : Poly n m) : Small n (fun i => limit (m i)) :=
  (Small.const (8:Nat)).mul (Small.pow2 ((Poly.const 2).mul hm))

theorem small_keys (hm : Poly n m) (h : ∀ i, Good (m i) (b i)) :
    Small n (fun i => keys (m i) (b i)) := by
  apply Small.list
  · simp only [keys,List.length_map]
    exact hm.mono fun i => (h i).length
  · apply ShortRows.image (xs:=b) (f:=fun i => keyRow (m i))
    exact Small.pair ((hm.reindex Sigma.fst).small.le fun p =>
      Nat.le_of_lt ((h p.1).positions _ p.2.property))
      (small_row (hm.reindex Sigma.fst) ((small_limit hm).reindex Sigma.fst)
        (v:=fun p : AtList b => p.2.val.2) fun p => (h p.1).entries _ p.2.property)

def read (hm : Poly n m) (hv : Known n x (fun i => row (m i) (v i)))
    (hi : Known n x k) (hlt : ∀ i, k i < m i) :
    Known n x (fun i => v i (k i)) := by
  apply (hv.nth hi.fast (hm.mono fun i => Nat.le_of_lt (hlt i)) (.int _ 0)).change
  intro i
  rw [row,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (hlt i)]
  rfl

def halved (hv : Known n x (fun i => row (m i) (v i))) :
    Known n x (fun i => row (m i) (half (v i))) := by
  have h := ShortRows.arg hv.small.items x
  apply (hv.map (f:=fun _ z => z/2) (h.idiv (.int _ 2))).change
  intro i
  rw [row,List.map_map]
  rfl

def slots (hm : Param n x m) (hv : Known n x (fun i => row (m i) (v i))) :
    Known n x (fun i => oddSlots (m i) (v i)) := by
  let l i := List.range (m i)
  have h := read (hm.poly.reindex Sigma.fst) (hv.member l)
    hm.known.indices fun p => List.mem_range.mp p.2.property
  have g := (h.imod (.int _ 2) (by intro; decide)).eq (.int _ 0)
  apply (Known.rangeList hm.fast hm.poly).filter
  exact g.not.change fun _ => by simp [decide_not]

def reduced {r : I → Vec} (hm : Poly n m)
    (hv : Known n x (fun i => row (m i) (v i)))
    (hp : Known n x k) (hk : ∀ i, k i < m i)
    (hr : Known n x (fun i => row (m i) (r i))) :
    Known n x (fun i => row (m i) (reduce (k i) (r i) (v i))) := by
  have e := ((read hm hv hp hk).imod (.int _ 2) (by intro; decide)).eq (.int _ 0)
  have a := hv.zipWith hr (.int _ 0) (.int _ 0) (· - ·) fun u t => u.isub t
  apply (Known.choose e hv a).change
  intro i
  by_cases h : v i (k i)%2 = 0
  · simp [h,reduce]
  · simp only [h,reduce,decide_false,↓reduceIte,Bool.false_eq_true,row]
    apply List.ext_getElem (by simp)
    intro j hj hu
    simp

end MSSC.Pivot
