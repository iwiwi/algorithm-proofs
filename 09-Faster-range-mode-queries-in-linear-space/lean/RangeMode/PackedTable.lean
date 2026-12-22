module

public import RangeMode.PackedSignals

@[expose] public section

/-! A single, input-independent table with all possible packets.
One record stores a count followed by the selected lane indices. -/
namespace RangeMode.Packed.Plan
open Probe Thin Digits

def decode (z : Plan) (v : Nat → Nat) (l : Nat) :=
  let dk := z.unpack (v 5) l
  let ek := z.unpack (v 11) l
  let x := z.unpack (v 4) l + dk + z.W - v 12
  let y := z.unpack (v 10) l + ek + z.W - v 13
  !(decide (dk ≤ z.W ∧ ek ≤ z.W)) ||
    decide (z.unpack (v 2) l ≤ z.unpack (v (z.index x y + 6)) l)

def mask (z : Plan) (addr l : Nat) := z.decode (lane z.packet addr) l

theorem decode_hit {z : Plan} (P : Prefixes) (u i j b : Nat) {l : Nat} (hl : l < z.t) :
    z.decode (z.signals P u i j b) l = z.keep P (z.sample P u) (pair z.t b l) i j := by
  have he : ∀ v < 4, z.signals P u i j b (v+6) = z.inputs P u j b v := by
    intro v hv
    simp only [signals,bundle,ite_eq_right (by omega : ¬v+6 < 6),ite_eq_left (by omega : v+6 < 12),
      Nat.add_sub_cancel]
  have e2 : z.signals P u i j b 2 = z.inputs P u i b 2 := rfl
  have e4 : z.signals P u i j b 4 = z.inputs P u i b 4 := rfl
  have e5 : z.signals P u i j b 5 = z.inputs P u i b 5 := rfl
  have e10 : z.signals P u i j b 10 = z.inputs P u j b 4 := rfl
  have e11 : z.signals P u i j b 11 = z.inputs P u j b 5 := rfl
  have e12 : z.signals P u i j b 12 = z.inc P i (z.sample P u) := rfl
  have e13 : z.signals P u i j b 13 = z.inc P j (z.sample P u) := rfl
  simp only [decode,e2,e4,e5,e10,e11,e12,e13,inc_side _ _ _ _ hl,res_side _ _ _ _ hl]
  rw [he _ (z.index_lt _ _),tag_side _ _ _ _ hl (z.index_lt _ _),
    tag_side _ _ _ _ hl (by decide : 2 < 4)]
  rfl

theorem decode_ext (z : Plan) {v w : Nat → Nat} (he : ∀ u < 14, v u = w u) (l : Nat) :
    z.decode v l = z.decode w l := by
  simp only [decode,he 2 (by decide),he 4 (by decide),he 5 (by decide),he 10 (by decide),
    he 11 (by decide),he 12 (by decide),he 13 (by decide)]
  have h : ∀ a b, v (z.index a b+6) = w (z.index a b+6) :=
    fun a b => he _ (by have := z.index_lt a b; omega)
  rw [h]

theorem mask_ok {z : Plan} (P : Prefixes) (u i j b : Nat) {l : Nat} (hl : l < z.t) :
    z.mask (z.address P u i j b) l = z.keep P (z.sample P u) (pair z.t b l) i j := by
  rw [mask,← decode_hit P u i j b hl]
  exact z.decode_ext (fun _ hv => read_lane (fun _ _ => z.signals_lt _ _ _ _ _ _) hv) _

def picks (z : Plan) (addr : Nat) := selected z.t (z.mask addr)
def tabSpace (z : Plan) := z.packet^14*(z.t+1)
def record (xs : List Nat) : Mem :=
  append 1 (fun _ => xs.length) (fun i => xs[i]?.getD 0)
def table (z : Plan) := pack (z.t+1) (fun addr => record (z.picks addr))

theorem tab_payload (z : Plan) : z.tabSpace ≤ z.Q*z.B := by
  have hk : z.t+1 ≤ z.D := by
    have h := z.heavy_cost
    have ht := z.tw
    have hw := z.wp
    have hv := z.four
    unfold s at h
    omega
  rw [z.cover,Nat.mul_comm z.D]; exact Nat.mul_le_mul z.fits_word hk

theorem tab_size (z : Plan) : z.tabSpace ≤ z.N := Nat.le_trans z.tab_payload z.sq_le

theorem table_at {z : Plan} {m : Mem} {a : Nat}
    (hm : Agrees z.tabSpace m z.table) (ha : a < z.packet^14) :
    Agrees (1+z.t) (view m (a*(z.t+1))) (record (z.picks a)) := by
  rw [Nat.add_comm 1]
  exact pack_at hm ha

theorem picks_le (z : Plan) (a : Nat) : (z.picks a).length ≤ z.t := by
  rw [picks,selected_length]
  simpa only [Nat.mul_one] using total_bound (n := z.t) (fun i _ => bit_le (z.mask a i))

theorem picks_spec {z : Plan} (P : Prefixes) (u i j b l : Nat) :
    l ∈ z.picks (z.address P u i j b) ↔
      l < z.t ∧ z.keep P (z.sample P u) (pair z.t b l) i j = true := by
  rw [picks,selected_mem]
  exact and_congr_right (fun hl => by rw [mask_ok P u i j b hl])

theorem picks_sum (z : Plan) (P : Prefixes) (u i j : Nat) :
    total z.B (fun b => (z.picks (z.address P u i j b)).length) =
      total z.D (fun k => bit (z.keep P (z.sample P u) k i j)) := by
  rw [z.d_eq,Corner.grid_total]
  apply total_congr; intro b _
  rw [picks,selected_length]
  apply total_congr; intro l hl
  rw [mask_ok P u i j b hl]

end RangeMode.Packed.Plan
