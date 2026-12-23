module

public import Fast.Operations

@[expose] public section
namespace Fast.Tab

variable {X A : Type} {Γ : Scope X A} {q : X → Modulus}
    {g c n x y : X → ℕ}

theorem Slice.slots_small (q : Slice) {g : ℕ} (h : g ≤ q.maxG) :
    q.slots g ≤ q.size := Nat.add_le_add_left h _

def FieldView.ordered (v : FieldView Γ q) (m : Form Γ g) (t : Form Γ c)
    (hm : ∀ z, g z ≤ (q z).maxG) : Check Γ (fun z => (q z).ordered (g z) (c z)) := by
  let u := v.v.lift m
  have h (z : Fiber g) := z.2.isLt.trans_le (hm z.1)
  have e (z : Fiber g) := (h z).trans (q z.1).g_size
  let l := u.slot (t.lift m) 0 (by decide) m.idx e
  let r := u.slot (t.lift m) 1 (by decide) m.idx e
  let j := u.index m.idx (fun z => (h z).le)
  let a := m.all ((l.test j).both (r.test j))
  let n := v.v.s
  let o := (v.v.lift n).slot (t.lift n) 4 (by decide) n.idx
    (fun z => z.2.isLt.trans (q z.1).s_size)
  exact (a.both (n.all (o.test ((v.v.index m hm).lift n)))).iff (fun _ => Iff.rfl)

/-- The environment in which the wire indices of the proposed circuit
are known to satisfy the ordering checks. -/
structure Candidate {X A : Type} (Γ : Scope X A) (q : X → Modulus) (g c : X → ℕ) where
  f : FieldView Γ q
  m : Form Γ g
  z : Form Γ c
  lim : ∀ i, g i ≤ (q i).maxG
  ok : ∀ i, (q i).ordered (g i) (c i)

namespace Candidate
variable (a : Candidate Γ q g c)

def lift (k : Form Γ n) :
    Candidate k.child (fun i => q i.1) (fun i => g i.1) (fun i => c i.1) :=
  ⟨a.f.lift k,a.m.lift k,a.z.lift k,fun i => a.lim i.1,fun i => a.ok i.1⟩

def gates (y₀ : Form Γ y) : Check Γ (fun z => ∀ i : Fin (g z),
    (q z).wire (y z) ((q z).s+1+i.val) =
    (q z).gate ((q z).atSlot (c z) 2 i.val) ((q z).atSlot (c z) 3 i.val)
      ((q z).wire (y z) ((q z).atSlot (c z) 0 i.val))
      ((q z).wire (y z) ((q z).atSlot (c z) 1 i.val))) := by
  let v := a.f.lift a.m
  have h (z : Fiber g) := z.2.isLt.trans_le (a.lim z.1)
  have hi (z : Fiber g) := (h z).trans (q z.1).g_size
  have he (z : Fiber g) : (q z.1).s+1+z.2.val < (q z.1).size :=
    (Nat.add_lt_add_left z.2.isLt _).trans_le ((q z.1).slots_small (a.lim z.1))
  let u := a.z.lift a.m
  let w := y₀.lift a.m
  let l := v.v.slot u 0 (by decide) a.m.idx hi
  let r := v.v.slot u 1 (by decide) a.m.idx hi
  let b := v.v.slot u 2 (by decide) a.m.idx hi
  let d := v.v.slot u 3 (by decide) a.m.idx hi
  let e := v.v.index a.m.idx (fun z => (h z).le)
  let t := v.v.wire w e he
  let left := v.v.wire w l (fun z => (((a.ok z.1).1 z.2).1).trans (he z))
  let right := v.v.wire w r (fun z => (((a.ok z.1).1 z.2).2).trans (he z))
  let out := v.combine b d left right (fun z => ((q z.1).slot_lt _ _ _).le)
    (fun z => ((q z.1).slot_lt _ _ _).le) (fun z => ((q z.1).wire_lt _ _).le)
    (fun z => ((q z.1).wire_lt _ _).le)
  exact a.m.all (t.same out)

def trace (x₀ : Form Γ x) (y₀ : Form Γ y) :
    Check Γ (fun z => (q z).traceOK (g z) (c z) (x z) (y z)) := by
  let n := a.f.v.s
  let v := a.f.lift n
  let u := a.f.v.wire y₀ (Form.num Γ 0) (fun z => (q z).pos_size)
  let r := n.idx.add (Form.num _ 1) (fun z => lt_of_le_of_lt z.2.isLt (n.lt z.1))
  let t := v.v.wire (y₀.lift n) r (fun z => lt_of_le_of_lt z.2.isLt (q z.1).s_size)
  let l := v.inputAt (x₀.lift n) n.idx (fun z => z.2.isLt)
  let out := v.v.slot (a.z.lift n) 4 (by decide) n.idx
    (fun z => z.2.isLt.trans (q z.1).s_size)
  let o := v.v.wire (y₀.lift n) out (fun z =>
    ((a.ok z.1).2 z.2).trans_le ((q z.1).slots_small (a.lim z.1)))
  let y' := v.resultAt (x₀.lift n) n.idx
  exact (u.zero.both ((n.all (t.same l)).both ((a.gates y₀).both
    (n.all (o.same y'))))).iff (fun _ => Iff.rfl)

def tests :
    Check Γ (fun z => ∀ u : Fin (q z).tapes, ∃ w : Fin (q z).tapes,
      (q z).traceOK (g z) (c z) u.val w.val) := by
  let n := a.f.v.tapes
  let m := n.lift n
  exact n.all (m.any (((a.lift n).lift m).trace (n.idx.lift m) m.idx))

end Candidate

namespace FieldView
variable (v : FieldView Γ q)

def accepts (m : Form Γ g) (t : Form Γ c) (h : ∀ z, g z ≤ (q z).maxG) :
    Check Γ (fun z => (q z).accepts (g z) (c z)) := by
  let p := fun z => (q z).ordered (g z) (c z)
  let a : Candidate (Γ.restrict p) (fun z => q z.val) (fun z => g z.val) (fun z => c z.val) :=
    ⟨v.pull Subtype.val,m.on p,t.on p,fun z => h z.val,fun z => z.property⟩
  let e := fun z => ∀ u : Fin (q z).tapes, ∃ w : Fin (q z).tapes,
    (q z).traceOK (g z) (c z) u.val w.val
  exact ((v.ordered m t h).guarded (q:=e) a.tests).iff (fun _ => Iff.rfl)

def possible (m : Form Γ g) (h : ∀ z, g z ≤ (q z).maxG) :
    Check Γ (fun z => (q z).possible (g z)) :=
  let n := v.v.descriptions
  (n.any ((v.lift n).accepts (m.lift n) n.idx (fun z => h z.1))).iff (fun _ => Iff.rfl)

def gates : Form Γ (fun z => (q z).gates) :=
  let n := v.v.maxG.add (Form.num _ 1) (fun z => by
    rw [v.v.cap]; exact (q z).gate_limit.trans (q z).base_lt)
  n.first ((v.lift n).possible n.idx (fun z => Nat.le_of_lt_succ z.2.isLt))
    (fun z => Nat.lt_succ_of_le (q z).gates_le) (fun z => (q z).gates_spec)
    (fun z _ h => (q z).gates_min h)

def program (m : Form Γ (fun z => (q z).gates)) :
    Form Γ (fun z => (q z).program) :=
  let n := v.v.descriptions
  n.first ((v.lift n).accepts (m.lift n) n.idx (fun z => (q z.1).gates_le))
    (fun z => (q z).program_lt) (fun z => (q z).accepted)
    (fun z _ h => (q z).program_min h)

end FieldView
end Fast.Tab
