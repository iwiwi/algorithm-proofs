module
public import Reach.Lattice

@[expose] public section

/-! Transfer the charge to edits at logical vertices.
No factor is lost for the number of subdivision labels. -/
namespace Reach.Tape
open Flux Layout
variable {a : Signal Nat} {c : Bool → Layout} {l m k : Layout}
    {old bank : Cache} {D C : PredV Nat} {u : Signal Nat → Signal Nat} {n : Nat}

theorem Layout.Split.filtered (s : Split a c) (t : List Nat) :
    dirt t (c false) + dirt t (c true) = dirt t (.fork a c) := by
  unfold dirt
  induction t with
  | nil => rfl
  | cons x t ih =>
    have sum : a x = true ↔ (c false).area x = true ∨ (c true).area x = true := by
      rw [s.all]
      exact ⟨fun ⟨i,h⟩ => by cases i; exact .inl h; exact .inr h,
        fun e => e.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩
    have off := s.apart false true x
    simp only [show (Layout.fork a c).area = a from rfl] at ih ⊢
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases l : (c false).area x <;> cases r : (c true).area x <;> cases g : a x <;>
      simp [l,r,g] at sum off ⊢ <;> omega

theorem Layout.Partition.events (h : l.Partition) (bank : Cache)
    {marks : List Nat} (all : ∀ x, D x → x ∈ marks) :
    fee bank D l ≤ (l.height+1)*(changes bank l + dirt marks l) := by
  induction l with
  | leaf =>
    rw [fee,height,changes,Nat.zero_add,Nat.one_mul]
    split
    · exact Nat.zero_le _
    · exact one_miss (by assumption) all
  | fork _ _ ih =>
    rw [fee]
    split
    · exact Nat.zero_le _
    · rename_i m
      have p := one_miss m all
      have eq := h.1.filtered marks
      rw [changes,height]
      exact combine_bills (ih false (h.2 false)) (ih true (h.2 true)) (by omega) (by omega)

theorem Layout.Partition.charge (h : l.Partition) (ok : Consistent old) (b : Budget D n) :
    fee old D l ≤ mergeCount old n l := by
  obtain ⟨v,m,x⟩ := b
  exact Nat.le_trans (h.events old x) (Nat.mul_le_mul_left _
    (Nat.add_le_add (charges ok l) (Nat.le_trans (List.length_filter_le _ _) m)))

def Available (old bank : Cache) (D C : PredV Nat) (u : Signal Nat → Signal Nat)
    (scope : Signal Nat) :=
  ∀ m : Layout, intact old D m → inside m.area scope → intact bank C (m.maps u)

theorem Available.restrict {scope z : Signal Nat}
    (h : Available old bank D C u scope) (m : inside z scope) :
    Available old bank D C u z :=
  fun _ o v => h _ o (fun _ t => m _ (v _ t))

theorem Available.transfer (a : Available old bank D C u l.area) (part : l.Partition) :
    fee bank C (l.maps u) ≤ fee old D l := by
  induction l with
  | leaf z =>
    by_cases o : intact old D (.leaf z)
    · rw [shared_free (a _ o (fun _ h => h))]; exact Nat.zero_le _
    rw [maps,fee,fee,ite_eq_right o]; split <;> omega
  | fork z c ih =>
    by_cases o : intact old D (.fork z c)
    · rw [shared_free (a _ o (fun _ h => h))]; exact Nat.zero_le _
    have s (i : Bool) := ih i (a.restrict (part.1.sub i)) (part.2 i)
    rw [maps,fee,fee,ite_eq_right o]
    split
    · exact Nat.zero_le _
    exact Nat.add_le_add_right (Nat.add_le_add (s false) (s true)) _

theorem Available.charged (a : Available old bank D C u l.area) (part : l.Partition)
    (ok : Consistent old) (b : Budget D n) :
    fee bank C (l.maps u) ≤ mergeCount old n l :=
  Nat.le_trans (a.transfer part) (part.charge ok b)

end Reach.Tape
