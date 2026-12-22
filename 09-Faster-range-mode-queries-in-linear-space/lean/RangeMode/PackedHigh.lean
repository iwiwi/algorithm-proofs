module

public import RangeMode.PackedExceptions

@[expose] public section

namespace RangeMode.Packed.Plan
open Thin Fringe

def highSpace (z : Plan) :=
  z.prefixSpace + (z.tagsSpace + (z.tabSpace + (z.s + z.dirSpace)))

def highMem (z : Plan) (P : Prefixes) : Mem :=
  append z.prefixSpace (z.prefixMem P)
    (append z.tagsSpace (z.tags P)
      (append z.tabSpace z.table (append z.s (z.samples P) (z.dir P))))

theorem high_size (z : Plan) : z.highSpace ≤ 61*z.N := by
  have ha := z.prefix_size
  have hb := z.tab_size
  have hc := z.heavy_cost
  have hd : z.B ≤ z.N := Nat.le_trans (Nat.le_mul_of_pos_left _ z.qp) z.sq_le
  have he := z.npos
  have hg := z.tags_size
  have hh := z.core_le
  rw [highSpace,dirSpace,reserve]
  omega

theorem high_compact {z : Plan} (h : z.D ≤ z.G) : z.highSpace ≤ 61*z.core := by
  have ha := z.prefix_payload
  have hb := z.tab_payload
  have hc := z.heavy_cost
  have hd := Nat.le_mul_of_pos_left z.B z.qp
  have he := z.core_pos
  have hh := core_payload h
  rw [highSpace,dirSpace,reserve,z.tags_payload]
  omega

def getBest (z : Plan) (c m tab v d : Mem) (i j : Nat) : Work Nat :=
  let x := z.fixup d i j
  match x.val with
  | none => Work.charge (x.time+8) (z.scan c m tab v i j)
  | some k => ⟨k,x.time+8⟩

def lookup (z : Plan) (c : Mem) (i j : Nat) : Work Nat :=
  let m := view c z.prefixSpace
  let tab := view m z.tagsSpace
  let v := view tab z.tabSpace
  let d := view v z.s
  z.getBest c m tab v d i j

theorem lookup_spec {z : Plan} {P : Prefixes} {c : Mem} (h : z.Counts P)
    (hc : Agrees z.highSpace c (z.highMem P))
    {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) (hij : i ≤ j) :
    let a := z.lookup c i j
    z.Wins P i j a.val ∧ a.time ≤ 5140*z.B+212 := by
  let m := view c z.prefixSpace
  let tab := view m z.tagsSpace
  let v := view tab z.tabSpace
  let d := view v z.s
  have hd : Agrees z.dirSpace d (z.dir P) :=
    right_part (right_part (right_part (right_part hc)))
  have ha := fixup_spec h hd hi hj
  have ht := z.fixup_time d i j
  change z.Wins P i j (z.getBest c m tab v d i j).val ∧
    (z.getBest c m tab v d i j).time ≤ _
  simp only [getBest]
  cases he : (z.fixup d i j).val with
  | some k =>
    rw [he] at ha
    exact ⟨ha,by dsimp only; omega⟩
  | none =>
    rw [he] at ha
    have hm : Agrees z.tagsSpace m (z.tags P) := left_part (right_part hc)
    have hh : Agrees z.tabSpace tab z.table := left_part (right_part (right_part hc))
    have hv : Agrees z.s v (z.samples P) := left_part (right_part (right_part (right_part hc)))
    obtain ⟨hx,hy⟩ := scan_spec h (left_part hc) hm hh hv hi hj hij ha
    exact ⟨hx,by dsimp only [Work.charge]; omega⟩

/-- Return the actual key and the exact count associated to the chosen
coordinate. Unused coordinates have value zero, including in the case
where the dummy key occurs in the input. -/
def high (z : Plan) (K : Keys) (c : Mem) (i j : Nat) : Work Best :=
  let a := z.lookup c i j
  ⟨⟨K a.val,score (z.preRead c) i j a.val⟩,a.time+256⟩

theorem high_spec {z : Plan} {P : Prefixes} {c : Mem} (h : z.Counts P)
    (hc : Agrees z.highSpace c (z.highMem P)) (K : Keys)
    {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) (hij : i ≤ j) :
    let a := z.high K c i j
    (∃ k, z.Wins P i j k ∧ a.val.key = K k ∧ a.val.freq = score P i j k) ∧
    a.time ≤ 5140*z.B+468 := by
  obtain ⟨h1,h2⟩ := lookup_spec h hc hi hj hij
  exact ⟨⟨_,h1,rfl,score_read h (left_part hc) hi hj h1.1⟩,by dsimp only [high]; omega⟩

end RangeMode.Packed.Plan
