module

public import Fast.View

@[expose] public section
namespace Fast.Tab

variable {X A : Type} {Γ : Scope X A} {f : X → ℕ} {q : X → Slice}

/-- Trial division inside a bounded table expression. -/
def Form.prime (v : Form Γ f) : Check Γ (fun x => (f x).Prime) := by
  let p := v.lift v
  let m := v.idx.add (Form.num _ 1) (fun x => lt_of_le_of_lt x.2.isLt (v.lt x.1))
  let e := (p.rem m (fun _ => Nat.zero_lt_succ _)).zero
  let h := (m.test p).both e
  let k := (Form.num Γ 2).le v
  apply (k.both (v.all (h.imp (m.same (Form.num _ 1))))).iff
  intro x
  change (2 ≤ f x ∧ ∀ i : Fin (f x), i.val+1 < f x ∧ f x % (i.val+1) = 0 → i.val+1=1) ↔ _
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2,h⟩
    refine ⟨h2,?_⟩
    intro a ha hd
    cases a with
    | zero => rw [zero_dvd_iff] at hd; omega
    | succ a => exact h ⟨a,by omega⟩ ⟨ha,Nat.mod_eq_zero_of_dvd hd⟩
  · exact fun h => ⟨h.1,fun i e => h.2 _ e.1 (Nat.dvd_of_mod_eq_zero e.2)⟩

def View.twice (v : View Γ q) : Form Γ (fun x => 2*(q x).s) :=
  (Form.num _ 2).mul v.s (fun x => v.small (by have := (q x).s_le_W; omega))

def View.suitable (v : View Γ q) (p : Form Γ f) :
    Check Γ (fun x => (q x).suitable (f x)) :=
  (p.prime.both ((v.s.test p).both (p.le v.twice))).iff (fun _ => Iff.rfl)

def View.findPrime (v : View Γ q) : Form Γ (fun x => (q x).field.p) :=
  let n := v.twice.add (Form.num _ 1)
    (fun x => v.small (by have := (q x).s_le_W; have := (q x).Wp; omega))
  n.first ((v.lift n).suitable n.idx) (fun x => Nat.lt_succ_of_le (q x).field_spec.2.2)
    (fun x => (q x).field_spec) (fun x _ e => (q x).field_min e)

def View.field (v : View Γ q) : FieldView Γ (fun x => (q x).field) :=
  ⟨v,v.findPrime⟩

variable {m : X → Modulus}

def FieldView.normal (v : FieldView Γ m) : Form Γ (fun x => (m x).normal) := by
  let u := v.lift v.p
  let f := v.p.idx.mul u.v.s (fun x => by
    rw [u.v.cap]
    exact (m x.1).small_mul (x.2.isLt.trans (m x.1).pbase).le
      (((m x.1).s_le_M).trans (m x.1).M_lt_base.le))
  exact v.p.first ((f.rem u.p (fun x => (m x.1).pp)).same (Form.num _ 1))
    (fun x => (m x).normal_lt) (fun x => (m x).normal_spec)
    (fun x _ e => (m x).normal_min e)

end Fast.Tab
