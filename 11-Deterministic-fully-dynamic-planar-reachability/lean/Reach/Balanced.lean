module
public import Reach.Height

@[expose] public section

/-! A balanced binary partition exists for every subcubic tree.
The construction here concerns existence and height, with no
worst-case update bound for this particular recursive choice. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a : Signal V} {v w : V} {e : E} {n k : Nat}

def Smaller (p : Ends V E) (t : PredV E) (U : List V) (n : Nat) :=
  ∀ b Y, Zone p t b Y → Y.length ≤ 2 → mass U b < n →
    Made p t b (credit (mass U b) Y.length)

theorem at_pivot (s : Data p t U L) (v : V) (n k : Nat) (down : Smaller p t U n)
    (m : Nat) :
    ∀ a X, Zone p t a X → permitted p a X v → Balanced p t U a X v n k →
      a v = true → mass U a = m → m ≤ n →
      Made p t a (credit n k - (localEdges p a X v).length) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a X z ok bal atV size le
    by_cases other : ∃ x, a x = true ∧ v ≠ x
    case neg => exact unit_made p t v _ atV other
    obtain ⟨e,w,h,good⟩ := pick_arm z atV other s.forest
    have few := must_fit z s h ok
    have left := h.swap.peel z s.forest
    have right := h.peel z s.forest
    have l := lower s.vertices left
    have r := lower s.vertices right
    have partition := split_mass s.forest h U
    have left' := ih _ (show mass U (branch p t a e w) < m by omega) _ _ left
      (h.keep_permitted s.forest ok good) (h.preserve s z bal) (h.swap.on s.forest)
      rfl (by omega)
    obtain ⟨cap,half⟩ := bal w e h
    have small : mass U (branch p t a e v) < n := by omega
    have right' := down _ _ right (by rw [List.length_cons]; omega) small
    have paid := pay r small half
    have room := slots_left z s h
    have inc := gain z s.forest h
    have lim := pivot_limit left s v
    exact Made.join h s.forest (z.sparse few) left' right'
      (by omega) (by rw [List.length_cons]; omega)

theorem recursively (s : Data p t U L) (n : Nat) :
    ∀ a X, Zone p t a X → X.length ≤ 2 → mass U a = n → Made p t a (credit n X.length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a X z small size
    obtain ⟨v,m,bal⟩ := median s z small
    have down : Smaller p t U n :=
      fun b Y q l shrink => ih (mass U b) shrink b Y q l rfl
    rw [size] at bal
    exact (at_pivot s v n X.length down n a X z (.inl small) bal m size
      (Nat.le_refl _)).lower (Nat.sub_le _ _)

theorem hierarchy (s : Data p t U L) (full : ∀ x y, Path (links p t) x y) :
    ∃ H, Clusters p t ones U.length H ∧ H ≤ 6*U.length.log2 := by
  have n : mass U ones = U.length := by
    exact List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)
  obtain ⟨N,H,q,l⟩ := recursively s U.length ones [] (top_zone p t s.vertices full)
    (by simp) n
  have eq := (q.leaves s.vertices).symm.trans n
  subst N
  exact ⟨H,q,by simpa [credit] using l⟩

end Reach.Centre
