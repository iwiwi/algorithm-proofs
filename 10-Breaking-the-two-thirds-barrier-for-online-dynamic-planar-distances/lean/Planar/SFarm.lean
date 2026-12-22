module
public import Planar.SRowMin

@[expose] public section

noncomputable section
namespace Planar.SCPU.Deck
open Cell QCircuit QPiece
open scoped Classical
variable (d : Deck) (q : d.Row → Prop) (s : d.V) (i : d.C.I)

def claim (v : d.C.V i) := ∃ h : (d.C.child i).active v, q ⟨i,v,h⟩
def rent (v : d.C.V i) := if d.claim q i v then d.b.cost s (d.link i v) else 0
def plot := (d.child i).grove (d.rent q s i) (d.claim q i)
def farm := sparse d.tag (d.plot q s) d.children
def layout := sparse d.tag (fun j => (d.child j).binder) d.children

theorem claim_iff (v : {v // (d.C.child i).active v}) :
    d.claim q i v.val ↔ q ⟨i,v⟩ :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨_,h⟩⟩

theorem plot_eq (u : d.C.V i → Nat) (h : ∀ v, d.claim q i v →
    u v = d.b.cost s (d.link i v)) :
    d.plot q s i = (d.child i).grove u (d.claim q i) :=
  (d.child i).stable _ _ _ fun v _ t => by rw [rent,ite_eq_left t,h v t]

theorem direct_eq (x : d.Row) :
    d.direct q s x = (d.child x.1).cheapest (d.rent q s x.1) (d.claim q x.1) d.ceiling x.2.val := by
  obtain ⟨j,v⟩ := x
  dsimp only
  apply Nat.le_antisymm
  · apply Pane.lower
    · exact Minimum.capped ..
    intro y a t
    unfold direct Minimum.selected
    apply Nat.le_trans (Minimum.below _ _ (d.rows.full ⟨j,y,a⟩))
    have z : q ⟨j,y,a⟩ ∧ (⟨j,y,a⟩ : d.Row).fst = (⟨j,v⟩ : d.Row).fst :=
      ⟨(d.claim_iff q j ⟨y,a⟩).mp t,rfl⟩
    dsimp only
    rw [ite_eq_left z,rent,ite_eq_left t]
    change d.b.cost s (d.link j y) + d.price j (d.link j y) (d.link j v.val) ≤ _
    rw [local_price];exact Nat.le_refl _
  · unfold direct Minimum.selected
    apply Minimum.limit (Minimum.capped ..)
    rintro ⟨l,y⟩ _
    split
    · rename_i t
      obtain ⟨h,u⟩ := t
      change l = j at u
      subst l
      have m := (d.claim_iff q j y).mpr h
      apply Nat.le_trans ((d.child j).upper (d.rent q s j) _ d.ceiling y.property m v.property)
      change _ ≤ d.b.cost s (d.link j y.val) + d.price j (d.link j y.val) (d.link j v.val)
      rw [local_price,rent,ite_eq_left m];exact Nat.le_refl _
    exact Minimum.capped ..

end Planar.SCPU.Deck
