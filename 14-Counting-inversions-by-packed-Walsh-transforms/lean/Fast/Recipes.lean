module

public import Fast.Entries

@[expose] public section
namespace Fast.Tab

/-- Packed fieldwise linear combination. -/
def coeffs : Guard := fun t => t.x < t.q.base ∧ t.y < t.q.base

def linear : Recipe coeffs (fun t => t.q.combine t.x t.y t.z t.w) := by
  let v := modulus coeffs
  let n := v.v.lanes
  let m := v.lift n
  let x := m.v.lane ((arg3 _).lift n) n.idx (fun i => i.2.isLt)
  let y := m.v.lane ((arg4 _).lift n) n.idx (fun i => i.2.isLt)
  let u := m.combine ((arg1 _).lift n) ((arg2 _).lift n) x y
    (fun i => i.1.property.1.le) (fun i => i.1.property.2.le)
    (fun i => (i.1.val.q.lane_lt _ i.2).le) (fun i => (i.1.val.q.lane_lt _ i.2).le)
  exact v.v.bundle u (fun i => i.1.val.q.packed_mod _)

/-- Signs and inverse normalization in the middle of the shift circuit. -/
def phase : Recipe full (fun t => t.q.phase t.x t.y) := by
  let v := modulus full
  let n := v.v.lanes
  let m := v.lift n
  let x := m.v.lane ((arg2 _).lift n) n.idx (fun i => i.2.isLt)
  let j := n.idx.div m.v.span (fun i => i.1.val.q.span_pos)
  let a := m.sign ((arg1 _).lift n) j
  let b := ((norm _).lift n).mul a (fun i => by
    rw [m.v.cap]
    exact i.1.val.q.small_mul (i.1.val.q.normal_lt.trans i.1.val.q.pbase).le
      ((sign_lt i.1.val.q.prime.le _ _ _).trans i.1.val.q.pbase).le)
  let c := b.rem m.p (fun i => i.1.val.q.pp)
  let k := c.mul x (fun i => by
    rw [m.v.cap]
    exact i.1.val.q.small_mul ((Nat.mod_lt _ i.1.val.q.pp).trans i.1.val.q.pbase).le
      (i.1.val.q.lane_lt _ i.2).le)
  exact v.v.bundle (k.rem m.p (fun i => i.1.val.q.pp)) (fun i => i.1.val.q.packed_mod _)

def rowIndex : Guard := fun t => t.x < t.q.s

def turn : Recipe rowIndex (fun t => t.q.turn t.x t.y) :=
  (modulus _).v.turn (arg1 _) (arg2 _) (fun t => t.property)

def spread : Recipe full (fun t => t.q.spread t.x) := (modulus _).v.spread (arg1 _)

def shrink : Recipe full (fun t => t.q.shrink t.x) := (modulus _).v.shrink (arg1 _)

end Fast.Tab
