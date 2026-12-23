module

public import Fast.Packed

@[expose] public section
namespace Fast.Tab

/-- The first four parameters are fixed for the lifetime of a table. -/
inductive Key where
  | height | chunk | modulus | normal | x | y | z | w
  deriving DecidableEq

def values (q : Modulus) (x y z w : ℕ) : Key → ℕ
  | .height => q.h
  | .chunk => q.ell
  | .modulus => q.p
  | .normal => q.normal
  | .x => x
  | .y => y
  | .z => z
  | .w => w

abbrev Table := Term Key

def value (e : Table) (q : Modulus) (x y z w : ℕ) : ℕ :=
  e.eval q.D (values q x y z w)

structure Entry where
  q : Modulus
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  hx : x < q.U
  hy : y < q.U
  hz : z < q.U
  hw : w < q.U

theorem Entry.small (e : Entry) (k : Key) :
    values e.q e.x e.y e.z e.w k < e.q.U := by
  cases k with
  | height => exact e.q.hs.trans e.q.s_lt
  | chunk =>
    have h := Nat.le_mul_of_pos_left e.q.ell e.q.hp
    have k := h.trans (e.q.a_le_L.trans e.q.L_le_W)
    exact e.q.word_lt (by change e.q.ell ≤ _; omega)
  | modulus => exact e.q.p_lt
  | normal => exact e.q.normal_lt.trans e.q.p_lt
  | x => exact e.hx
  | y => exact e.hy
  | z => exact e.hz
  | w => exact e.hw

abbrev Guard := Entry → Prop
abbrev Function4 := Entry → ℕ
def full : Guard := fun _ => True

def ctx (p : Guard) : Scope (Subtype p) Key where
  width e := e.val.q.D
  env e := values e.val.q e.val.x e.val.y e.val.z e.val.w
  enough e := e.val.q.width
  small e := e.val.small

def modulus (p : Guard) : FieldView (ctx p) (fun t => t.val.q) :=
  ⟨⟨fun _ => rfl,Form.arg (ctx p) Key.height,Form.arg (ctx p) Key.chunk⟩,Form.arg (ctx p) Key.modulus⟩

def norm (p : Guard) : Form (ctx p) (fun t => t.val.q.normal) := Form.arg (ctx p) Key.normal
def arg1 (p : Guard) : Form (ctx p) (fun t => t.val.x) := Form.arg (ctx p) Key.x
def arg2 (p : Guard) : Form (ctx p) (fun t => t.val.y) := Form.arg (ctx p) Key.y
def arg3 (p : Guard) : Form (ctx p) (fun t => t.val.z) := Form.arg (ctx p) Key.z
def arg4 (p : Guard) : Form (ctx p) (fun t => t.val.w) := Form.arg (ctx p) Key.w

abbrev Recipe (p : Guard) (f : Function4) := Form (ctx p) (fun t => f t.val)

theorem value_of {p : Guard} {f : Function4} (e : Recipe p f) (t : Entry) (h : p t) :
    value e.term t.q t.x t.y t.z t.w = f t := e.ok ⟨t,h⟩

namespace View

variable {X A : Type} {Γ : Scope X A} {q : X → Slice} {x k : X → ℕ} (v : View Γ q)

def span : Form Γ (fun t => (q t).span) :=
  v.B.mul v.ell (fun t => v.small (by
    have e := Nat.le_mul_of_pos_left (q t).span (q t).sp
    rw [← (q t).lane_count] at e
    change (q t).span ≤ _
    have := (q t).lanes_le; omega))

def block : Form Γ (fun t => (q t).block) :=
  v.B.mul v.piece (fun t => v.small (by
    change (q t).block ≤ _
    have := (q t).block_le; omega))

def two : Form Γ (fun t => 2*(q t).h) :=
  (Form.num Γ 2).mul v.h (fun t => v.small (by have := (q t).h_le_W; omega))

def plain (u : Form Γ x) (i : Form Γ k) (hi : ∀ t, k t < (q t).lanes) :
    Form Γ (fun t => get (q t).h (x t) (k t)) :=
  u.read v.h i (fun t => v.bits (by have := (q t).h_le_W; omega))
    (fun t => v.bits (by have := Nat.mul_le_mul_right (q t).h (hi t).le
                         rw [← (q t).Wlane] at this
                         omega))

def lane (u : Form Γ x) (i : Form Γ k) (hi : ∀ t, k t < (q t).lanes) :
    Form Γ (fun t => get (2*(q t).h) (x t) (k t)) :=
  u.read v.two i (fun t => v.bits (by have := (q t).h_le_W; omega))
    (fun t => v.bits (by
      have h := Nat.mul_le_mul_right (q t).h (hi t).le
      rw [← (q t).Wlane] at h
      rw [Nat.mul_left_comm]
      omega))

def bundle {f : Fiber (fun t => (q t).lanes) → ℕ}
    (z : Form v.lanes.child f) (e : ∀ t, f t < 2^(2*(q t.1).h)) :
    Form Γ (fun t => (q t).pack (fun i => f ⟨t,i⟩)) :=
  v.lanes.joined v.two z (fun t => v.bits
    (by rw [Nat.mul_left_comm,← (q t).Wlane]; omega)) e

def spread (u : Form Γ x) : Form Γ (fun t => (q t).spread (x t)) :=
  let n := v.lanes
  let z := (v.lift n).plain (u.lift n) n.idx (fun t => t.2.isLt)
  v.bundle z (fun t => (q t.1).spread_good _ t.2)

def shrink (u : Form Γ x) : Form Γ (fun t => (q t).shrink (x t)) :=
  let n := v.lanes
  let a := v.lift n
  let z := (a.lane (u.lift n) n.idx (fun t => t.2.isLt)).rem a.s (fun t => (q t.1).sp)
  n.joined v.h z (fun t => v.bits (by rw [← (q t).Wlane]; omega))
    (fun t => Nat.mod_lt _ (q t.1).sp)

def turn (i : Form Γ k) (u : Form Γ x) (hi : ∀ t, k t < (q t).s) :
    Form Γ (fun t => (q t).turn (k t) (x t)) := by
  let n := v.s
  let a := v.lift n
  let j := a.xor (i.lift n) n.idx (fun t => hi t.1) (fun t => t.2.isLt)
  let z := (u.lift n).read a.block j (fun t => a.bits (by have := (q t.1).block_le; omega))
    (fun t => a.bits (by
      have e := Nat.mul_le_mul_right (q t.1).block (Nat.xor_lt_two_pow (hi t.1) t.2.isLt).le
      rw [← Slice.s, (q t.1).block_row] at e
      exact e.trans (by omega)))
  exact n.joined v.block z (fun t => v.bits (by rw [(q t).block_row]; omega))
    (fun t => get_lt _ _ _)

end View
end Fast.Tab
