module

public import Fast.Chips

@[expose] public section
namespace Fast.Tab
namespace View

variable {X A : Type} {Γ : Scope X A} {q : X → Slice} {x n d : X → ℕ} (v : View Γ q)

def recordAt (z : Form Γ x) (i : Form Γ n) (hi : ∀ t, n t < (q t).B) :
    Form Γ (fun t => get (q t).L (x t) (n t)) :=
  z.read v.L i (fun t => v.bits (by have := (q t).L_le_W; omega))
    (fun t => v.bits (by
      have e := Nat.mul_le_mul_right (q t).L (hi t).le
      rw [← (q t).Wrow] at e; omega))

def blockAt (z : Form Γ x) (i : Form Γ n) (hi : ∀ t, n t < (q t).s) :
    Form Γ (fun t => get (q t).block (x t) (n t)) :=
  z.read v.block i (fun t => v.bits (by have := (q t).block_le; omega))
    (fun t => v.bits (by
      have e := Nat.mul_le_mul_right (q t).block (hi t).le
      rw [(q t).block_row] at e; omega))

def splitRow (b : Form Γ d) (u : Form Γ x) (hb : ∀ t, 0 < d t) :
    Form Γ (fun t => (q t).splitRow (d t) (x t)) := by
  let l := v.s
  let m := v.lift l
  let j := m.B
  let g := m.lift j
  let r := g.recordAt ((u.lift l).lift j) j.idx (fun t => t.2.isLt)
  let w := r.rem ((b.lift l).lift j) (fun t => hb t.1.1)
  let c := g.chip w (l.idx.lift j) (fun t => t.1.2.isLt.trans_le (q t.1.1).s_le_M)
  let z := j.joined m.piece c (fun t => m.bits (by
    change (q t.1).block ≤ _
    have := (q t.1).block_le; omega)) (fun _ => get_lt _ _ _)
  exact l.joined v.block z (fun t => v.bits (by rw [(q t).block_row]; omega))
    (fun _ => join_lt (fun _ => get_lt _ _ _))

def glueRow (u : Form Γ x) : Form Γ (fun t => (q t).glueRow (x t)) := by
  let l := v.B
  let m := v.lift l
  let i := m.s
  let g := m.lift i
  let r := g.blockAt ((u.lift l).lift i) i.idx (fun t => t.2.isLt)
  let c := g.chip r (l.idx.lift i) (fun t =>
    t.1.2.isLt.trans_le (Nat.le_mul_of_pos_left _ (q t.1.1).sp))
  let z := i.joined m.piece c (fun t => m.bits (by
    change (q t.1).L ≤ _
    have := (q t.1).L_le_W; omega)) (fun _ => get_lt _ _ _)
  exact l.joined v.L z (fun t => v.bits (by rw [← (q t).Wrow]; omega))
    (fun _ => join_lt (fun _ => get_lt _ _ _))

def tags (b : Form Γ d) (u : Form Γ x) (hb : ∀ t, 0 < d t) :
    Form Γ (fun t => (q t).tags (d t) (x t)) := by
  let l := v.B
  let m := v.lift l
  let r := m.recordAt (u.lift l) l.idx (fun t => t.2.isLt)
  let z := (r.div (b.lift l) (fun t => hb t.1)).rem m.s (fun t => (q t.1).sp)
  exact l.joined v.h z (fun t => v.bits (by have := (q t).Btags; omega))
    (fun t => Nat.mod_lt _ (q t.1).sp)

end View

def divisor : Guard := fun t => 0 < t.x

def splitRow : Recipe divisor (fun t => t.q.splitRow t.x t.y) :=
  (modulus _).v.splitRow (arg1 _) (arg2 _) (fun t => t.property)

def glueRow : Recipe full (fun t => t.q.glueRow t.x) :=
  (modulus _).v.glueRow (arg1 _)

def tags : Recipe divisor (fun t => t.q.tags t.x t.y) :=
  (modulus _).v.tags (arg1 _) (arg2 _) (fun t => t.property)

end Fast.Tab
