module

public import Convolution.Ultra.Pass

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Keep the same three programs for every width, and expose a
single degree for all their short computations. -/

namespace MSSC.Ultra

open Heavy

structure Instance where
  q : Digit
  r : Rows
  full : Full q.n r
  count : volume q.n r ≤ 3^q.n

namespace Instance

theorem ready : Ready q r := ⟨full,count⟩

abbrev Yes := {z : Instance // exactRows z.q z.r}
theorem accepted : Ready (fun z : Yes => z.val.q) (fun z => z.val.r) :=
  ⟨fun z => z.val.full,fun z => z.val.count⟩

def pick := ready.selection
def predict := ready.offsetsCode
def survivors := accepted.forward (fun z => z.property)

structure Cost (e : Nat) : Prop where
  lower : 2 ≤ e
  pick : Pivot.Degree Instance.pick e
  predict : Pivot.Degree Instance.predict e
  survivors : Pivot.Degree Instance.survivors e

theorem bounded : ∃ e, Cost e := by
  obtain ⟨a,h⟩ := pick.realized
  obtain ⟨b,g⟩ := predict.realized
  obtain ⟨c,f⟩ := survivors.realized
  refine ⟨2+a+b+c,by omega,?_,?_,?_⟩
  · exact Pivot.Degree.up (g:=pick) (e:=a) h (by omega)
  · exact Pivot.Degree.up (g:=predict) (e:=b) g (by omega)
  · exact Pivot.Degree.up (g:=survivors) (e:=c) f (by omega)

end Instance

variable {I J : Type} {n d w : I → Nat} {q : I → Digit} {r : I → Rows}

def Ready.job (h : Ready q r) (i : I) : Instance :=
  ⟨_,_,h.full i,h.count i⟩

def Ready.yes (h : Ready q r) (ht : ∀ i, exactRows (q i) (r i)) (i : I) : Instance.Yes :=
  ⟨h.job i,ht i⟩

/-- The accounting parameter n and the dimension d can differ.
One extra unit in the polynomial exponent pays for the short work. -/
structure Credit (n d w : I → Nat) : Prop where
  pos : ∀ i, 0 < w i
  cost : ∀ i, ∃ e, Instance.Cost e ∧
    (Pivot.amount (d i)+2)^e * (1+1) ≤ (n i+2)*(w i+1)

theorem Credit.reindex (h : Credit n d w) (p : J → I) :
    Credit (fun j => n (p j)) (fun j => d (p j)) (fun j => w (p j)) :=
  ⟨fun _ => h.pos _,fun _ => h.cost _⟩

theorem Credit.square (h : Credit n d w) :
    Within n (fun i => (Pivot.amount (d i)+2)^2 * (1+1)) w := by
  refine ⟨1,fun i => ?_⟩
  obtain ⟨e,he,le⟩ := h.cost i
  rw [Nat.pow_one]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he.lower)) le

end MSSC.Ultra
