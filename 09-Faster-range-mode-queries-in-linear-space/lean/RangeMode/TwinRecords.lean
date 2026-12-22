module

public import RangeMode.TwinGrid

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

theorem limit {p : Grid} {P : Prefixes} {rev : Bool} {u v k : Nat}
    (h : p.mask P rev u v k) : k < p.D :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem patch_small (p : Grid) (P : Prefixes) (rev : Bool) (u v : Nat) :
    p.s.Small (p.patch P rev u v) := by
  apply Nat.le_trans ((p.z rev).patch_small ..)
  change p.s.w*p.B ≤ 9*p.s.w*p.B
  rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)

theorem few {p : Grid} (hsize : p.balanced) {P : Prefixes} {g h : Nat}
    (hg : g ≤ h) (hl : p.lost P g h = false) (rev : Bool) :
    let z := p.z rev
    weight p.bins.span (p.mask P rev (z.left g h) (z.right g h)) ≤ 9*p.bins.B*p.bins.t := by
  intro z
  rw [trim p.sp (fun _ hx => Nat.lt_of_lt_of_le (limit hx) p.contained),p.eqt,p.eqB]
  apply Nat.le_trans (Zone.list_size (phase_spec hg hl rev).2)
  change 9*p.s.w*p.bucket ≤ 9*p.s.B*p.s.t
  rw [Nat.mul_assoc,hsize,Nat.mul_assoc]; exact Nat.le_refl _

theorem cover {p : Grid} {P : Prefixes} {g h k : Nat}
    (hp : p.a.b.Monotone P) (hk : k < p.D)
    (ha : p.a.b.active P g k) (hb : p.a.b.active P h k)
    (he : (p.a.graph P).edge g h k) (hf : p.a.free P g k) :
    p.patch P false g h k ∨ p.patch P true h g k ∨
      (p.mask P true h g k ∧ p.mask P false g h k) := by
  rcases Zone.contains (z := p.z false) (l := p.phase P false g h) rfl hp hk ha hb he hf with h|h'
  · exact Or.inl h
  rcases reverse_hit (z := p.z true) (l := p.phase P true h g) rfl hp hk ha hb he hf with h|h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨h,h'⟩)

def X (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.s.X P g h (p.a.cut P g h z) 0
def Y (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.s.Y P g h (p.a.cut P g h z) 0

def common (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.bins.shared (p.mask P true h g) (p.mask P false g h) (p.X P g h z) (p.Y P g h z)

theorem coincidence {p : Grid} {P : Prefixes} {g h k z : Nat} (hx : p.mask P true h g k)
    (hy : p.mask P false g h k) (hf : p.a.free P g k)
    (hc : p.a.b.quotient P g k+p.a.cut P g h z=p.a.b.quotient P h k) :
    p.common P g h z k :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,
    decide_eq_true (congrArg (·%p.bins.base) (Screen.hit (s := p.s) hf hc 0))⟩

end Grid

end RangeMode.Twin
