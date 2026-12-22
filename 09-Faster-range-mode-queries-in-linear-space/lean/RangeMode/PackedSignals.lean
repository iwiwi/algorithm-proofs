module

public import RangeMode.PackedPrefix

@[expose] public section

/-! Five words of shared metadata per (pivot, group of rows, group
of keys). Along with one word of increments they supply six of the
fourteen entries in a lookup-table address. -/
namespace RangeMode.Packed.Plan
open Thin Digits

def datum (z : Plan) (P : Prefixes) (p k g slot : Nat) :=
  if slot = 4 then z.res P p k g else z.tag P p k g slot

def metadata (z : Plan) (P : Prefixes) (u g b slot : Nat) :=
  z.word (fun l => z.datum P (z.sample P u) (pair z.t b l) g slot)

theorem datum_lt (z : Plan) (P : Prefixes) (p k g v : Nat) : z.datum P p k g v < z.radix := by
  rw [datum]
  split
  · exact Nat.lt_trans (Nat.mod_lt _ z.sp) z.wide.2.1
  · exact Nat.lt_of_le_of_lt (z.label_bound _ _) z.wide.2.2.1

def tagsSpace (z : Plan) := z.s*(z.G*(z.B*5))
def tags (z : Plan) (P : Prefixes) :=
  pack (z.G*(z.B*5)) (fun u => pack (z.B*5) (fun g =>
    pack 5 (fun b slot => z.metadata P u g b slot)))

theorem tags_payload (z : Plan) : z.tagsSpace = 20*(z.Q*z.B) := by
  rw [tagsSpace,s,z.grid]; grind

theorem tags_size (z : Plan) : z.tagsSpace ≤ 20*z.N := by
  calc
    _ = 20*(z.G*z.W*z.B) := by rw [tagsSpace,s]; grind
    _ ≤ _ := by rw [← z.grid]; exact Nat.mul_le_mul_left _ z.sq_le

def getTag (z : Plan) (m : Mem) (u g b slot : Nat) :=
  (view (view (view m (u*(z.G*(z.B*5)))) (g*(z.B*5))) (b*5) slot).toNat

theorem getTag_ok {z : Plan} {P : Prefixes} {m : Mem}
    (hm : Agrees z.tagsSpace m (z.tags P)) {u g b slot : Nat} (hu : u < z.s)
    (hg : g < z.G) (hb : b < z.B) (hv : slot < 5) :
    z.getTag m u g b slot = z.metadata P u g b slot := by
  have he := pack_at (pack_at (pack_at hm hu) hg) hb slot hv
  rw [getTag,he,Int.toNat_natCast]

def inputs (z : Plan) (P : Prefixes) (u i b : Nat) := fun v =>
  if v = 5 then z.increments P i b else z.metadata P u (z.macroOf i) b v

def readSide (z : Plan) (c m : Mem) (u i b : Nat) := fun v =>
  if v = 5 then z.incRead c i b else z.getTag m u (z.macroOf i) b v

theorem side_eq {z : Plan} {P : Prefixes} {c m : Mem}
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hm : Agrees z.tagsSpace m (z.tags P))
    {u i b v : Nat} (hu : u < z.s) (hi : i < z.Q) (hb : b < z.B) (hv : v < 6) :
    z.readSide c m u i b v = z.inputs P u i b v := by
  rw [readSide,inputs]
  split
  · exact incRead_ok hc hi hb
  · exact getTag_ok hm hu (macro_lt hi) hb (by omega)

theorem inputs_lt (z : Plan) (P : Prefixes) (u i b v : Nat) :
    z.inputs P u i b v < z.packet := by
  rw [inputs]; split
  · exact word_fit fun _ _ => z.increments_fit _ _ _
  · exact word_fit fun _ _ => z.datum_lt _ _ _ _ _

theorem inc_side {z : Plan} (P : Prefixes) (u i b : Nat) {l : Nat} (hl : l < z.t) :
    z.unpack (z.inputs P u i b 5) l = z.inc P i (pair z.t b l) := by
  rw [inputs,ite_eq_left rfl,increments,unpack_word (fun _ _ => z.increments_fit _ _ _) hl]

theorem res_side {z : Plan} (P : Prefixes) (u i b : Nat) {l : Nat} (hl : l < z.t) :
    z.unpack (z.inputs P u i b 4) l =
      z.res P (z.sample P u) (pair z.t b l) (z.macroOf i) := by
  rw [inputs,ite_eq_right (by decide : 4 ≠ 5),metadata,unpack_word (fun _ _ => z.datum_lt _ _ _ _ _) hl,
    datum,ite_eq_left rfl]

theorem tag_side {z : Plan} (P : Prefixes) (u i b : Nat) {l v : Nat} (hl : l < z.t) (hv : v < 4) :
    z.unpack (z.inputs P u i b v) l =
      z.tag P (z.sample P u) (pair z.t b l) (z.macroOf i) v := by
  rw [inputs,ite_eq_right (by omega : v ≠ 5),metadata,unpack_word (fun _ _ => z.datum_lt _ _ _ _ _) hl,
    datum,ite_eq_right (by omega : v ≠ 4)]

def bundle (a b : Nat → Nat) (c d : Nat) (i : Nat) :=
  if i < 6 then a i else if i < 12 then b (i-6) else if i = 12 then c else d

def signals (z : Plan) (P : Prefixes) (u i j b : Nat) :=
  bundle (z.inputs P u i b) (z.inputs P u j b)
    (z.inc P i (z.sample P u)) (z.inc P j (z.sample P u))

theorem signals_lt (z : Plan) (P : Prefixes) (u i j b v : Nat) :
    z.signals P u i j b v < z.packet := by
  unfold signals bundle
  split
  · exact z.inputs_lt _ _ _ _ _
  split
  · exact z.inputs_lt _ _ _ _ _
  split <;> exact Nat.lt_of_lt_of_le (z.increments_fit _ _ _) z.radix_le

def address (z : Plan) (P : Prefixes) (u i j b : Nat) :=
  encode z.packet 14 (z.signals P u i j b)

theorem address_bound (z : Plan) (P : Prefixes) (u i j b : Nat) :
    z.address P u i j b < z.packet^14 := encode_lt (fun _ _ => z.signals_lt _ _ _ _ _ _)

def tablePos (z : Plan) (c m : Mem) (u p i j b : Nat) :=
  encode z.packet 14 (bundle (z.readSide c m u i b) (z.readSide c m u j b)
    (z.diffRead c i p) (z.diffRead c j p))

theorem tablePos_eq {z : Plan} {P : Prefixes} {c m : Mem}
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hm : Agrees z.tagsSpace m (z.tags P))
    {u i j b : Nat} (hu : u < z.s) (hi : i < z.Q) (hj : j < z.Q) (hb : b < z.B) :
    z.tablePos c m u (z.sample P u) i j b = z.address P u i j b := by
  rw [tablePos,diffRead_ok hc hi (z.sample_lt _ _),diffRead_ok hc hj (z.sample_lt _ _)]
  apply encode_eq
  intro v hv
  rw [signals,bundle,bundle]
  split
  · exact side_eq hc hm hu hi hb (by omega)
  split
  · exact side_eq hc hm hu hj hb (by omega)
  rfl

end RangeMode.Packed.Plan
