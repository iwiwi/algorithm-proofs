module

public import RangeMode.PackedScale
public import RangeMode.LinearFields

@[expose] public section

/-! Explicit finite-width image. An interval identifier can be as large
as Q squared. We budget for those identifiers as well as original keys. -/
namespace RangeMode.Packed
open Thin

theorem uint {x M : Nat} (h : x < M) : 0 ≤ (x : Int) ∧ (x : Int) < M := by omega

theorem Blocks.fields {v : Rows} {rows cap w reserve M : Nat}
    (hr : rows < M) (hv : ∀ i j, v i j < M) :
    Unsigned (Blocks.index v rows cap w) (Blocks.words rows reserve) M := by
  dsimp only [Blocks.index,Blocks.words]
  apply unsigned_append
  · exact fun _ _ => uint (hv _ _)
  apply unsigned_append
  · intro i hi
    dsimp only
    split
    · rename_i hf
      have hx := (Bucket.rank_spec (selected_mem.mpr ⟨hi,hf⟩)).1
      have hm : (selected rows (Blocks.long v cap w)).length ≤ rows := by
        simpa [selected] using List.length_filter_le (Blocks.long v cap w) (List.range rows)
      exact uint (by omega)
    · omega
  · exact fun _ _ => uint (hv _ _)

theorem record_fields {M w : Nat} {xs : List Nat} (hl : xs.length < M)
    (h : ∀ x ∈ xs, x < M) : Unsigned (Plan.record xs) (1+w) M := by
  apply unsigned_append (fun _ _ => uint hl)
  intro k _
  dsimp only
  cases he : xs[k]? with
  | none => exact uint (Nat.zero_lt_of_lt hl)
  | some x => exact uint (h _ (List.mem_of_getElem? he))

namespace Plan

def Room (z : Plan) (M : Nat) := z.N*z.N+100*z.N < M

theorem Room.N {z : Plan} {M : Nat} (h : z.Room M) : z.N < M := by unfold Room at h; omega

theorem Room.D {z : Plan} {M : Nat} (h : z.Room M) : z.D < M :=
  Nat.lt_of_le_of_lt z.dn h.N

theorem Room.t {z : Plan} {M : Nat} (h : z.Room M) : z.t < M := by
  have h1 := z.tw
  have h2 := z.heavy_cost
  have h3 := z.four
  have h4 := h.D
  unfold s at h2; omega

theorem field_word {z : Plan} {M : Nat} (h : z.Room M) {f : Nat → Nat}
    (hf : ∀ k < z.t, f k < z.radix) : z.word f < M := by
  have hi : z.packet ≤ z.F := Nat.le_trans (Nat.le_self_pow (by decide : 14 ≠ 0) _)
    z.fits_word
  exact Nat.lt_trans (encode_lt hf) (Nat.lt_of_le_of_lt (Nat.le_trans hi z.fn) h.N)

theorem field_low {z : Plan} {M : Nat} (h : z.Room M) (A : List Nat) :
    Unsigned (z.lowMem A) z.lowSpace M := by
  apply unsigned_append
  · apply Blocks.fields (by rw [z.sq]; exact h.N)
    intro i j
    exact Nat.lt_of_le_of_lt (threshold_le _ _ _) (Nat.lt_of_le_of_lt z.qw h.N)
  · intro i _
    apply uint; apply field_word h; intro _ _
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) z.wide.2.2.2

theorem field_prefix {z : Plan} {M : Nat} {P : Prefixes} (h : z.Room M) (hc : z.Counts P) :
    Unsigned (z.prefixMem P) z.prefixSpace M := by
  apply unsigned_append
  · apply Blocks.fields (Nat.lt_of_le_of_lt z.mw h.N)
    exact fun i _ => Nat.lt_of_le_of_lt (hc.bound _ (Nat.mod_lt i z.dp) _) h.N
  · intro i _
    exact uint (field_word h (fun _ _ => z.increments_fit _ _ _))

theorem field_tags {z : Plan} {M : Nat} (h : z.Room M) (P : Prefixes) :
    Unsigned (z.tags P) z.tagsSpace M := by
  apply unsigned_pack; intro u _
  apply unsigned_pack; intro g _
  apply unsigned_pack; intro b _ v _
  exact uint (field_word h (fun _ _ => z.datum_lt _ _ _ _ _))

theorem field_table {z : Plan} {M : Nat} (h : z.Room M) : Unsigned z.table z.tabSpace M := by
  apply unsigned_pack; intro a _
  rw [Nat.add_comm z.t]
  apply record_fields (Nat.lt_of_le_of_lt (z.picks_le _) h.t)
  exact fun _ hx => Nat.lt_trans (selected_mem.mp hx).1 h.t

theorem field_dir {z : Plan} {M : Nat} {P : Prefixes} (h : z.Room M) (hc : z.Counts P) :
    Unsigned (z.dir P) z.dirSpace M := by
  dsimp only [dir,dirSpace]
  apply unsigned_append
  · apply record_fields
    · have he : (z.marked P).length ≤ z.reserve := by
        simpa [marked,Directory.sorted,reserve] using ex_count hc
      have hc' := z.core_le
      unfold Room at h
      unfold reserve at he; omega
    · intro x hx
      have he : x ∈ z.exceptions P := by simpa [marked,Directory.sorted] using hx
      have hu : x < z.Q*z.Q := (selected_mem.mp he).1
      have hs := Nat.mul_le_mul z.qw z.qw
      unfold Room at h; omega
  · intro i _
    exact uint (Nat.lt_trans (Directory.champion_spec z.dp _).1 h.D)

theorem fieldsWith {z : Plan} {shelf : Shelf z} {A : List Nat} {M : Nat} (h : z.Room M) (hn : A.length < z.Q*z.B)
    (keys : ∀ x ∈ A, x < M) (hs : Unsigned (shelf.emit A) shelf.cells M) :
    Unsigned (z.buildWith shelf A) (z.bodyWith shelf A.length) M := by
  have hc := counts_actual hn
  have hn' := h.N
  have ha := z.sq_le
  apply unsigned_append (Linear.positionFields (by omega) keys)
  apply unsigned_append
  · intro k _; apply uint
    unfold keyAt coords
    rw [z.f_pow]
    exact palette_fields (by omega) keys k
  apply unsigned_append _ hs
  apply unsigned_append (field_prefix h hc)
  apply unsigned_append (field_tags h _)
  apply unsigned_append (field_table h)
  apply unsigned_append _ (field_dir h hc)
  exact fun _ _ => uint (Nat.lt_trans (z.sample_lt _ _) h.D)

def imageWith (z : Plan) (shelf : Shelf z) (A : List Nat) (i : Nat) :=
  if i < z.bodyWith shelf A.length then (z.buildWith shelf A i).toNat else 0

theorem imageWith_spec {z : Plan} {shelf : Shelf z} {A : List Nat} {M : Nat} (h : z.Room M) (hn : A.length < z.Q*z.B)
    (keys : ∀ x ∈ A, x < M) (hs : Unsigned (shelf.emit A) shelf.cells M) :
    (∀ i, z.imageWith shelf A i < M) ∧ (∀ i, z.bodyWith shelf A.length ≤ i → z.imageWith shelf A i = 0) ∧
    Agrees (z.bodyWith shelf A.length) (Linear.access (z.imageWith shelf A)) (z.buildWith shelf A) := by
  have hh := fieldsWith h hn keys hs
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold imageWith
    split
    · have ht := hh i (by assumption); omega
    · exact Nat.zero_lt_of_lt h.N
  · intro i hi; exact ite_eq_right (Nat.not_lt.mpr hi)
  · intro i hi
    simp only [Linear.access,imageWith,ite_eq_left hi,Int.toNat_of_nonneg (hh i hi).1]

def image (z : Plan) := z.imageWith z.basic

theorem fields {z : Plan} {A : List Nat} {M : Nat} (h : z.Room M) (hn : A.length < z.Q*z.B)
    (keys : ∀ x ∈ A, x < M) : Unsigned (z.build A) (z.body A.length) M :=
  fieldsWith (shelf := z.basic) h hn keys (field_low h A)

theorem image_spec {z : Plan} {A : List Nat} {M : Nat} (h : z.Room M) (hn : A.length < z.Q*z.B)
    (keys : ∀ x ∈ A, x < M) :
    (∀ i, z.image A i < M) ∧ (∀ i, z.body A.length ≤ i → z.image A i = 0) ∧
    Agrees (z.body A.length) (Linear.access (z.image A)) (z.build A) :=
  imageWith_spec (shelf := z.basic) h hn keys (field_low h A)

end Plan
end RangeMode.Packed
