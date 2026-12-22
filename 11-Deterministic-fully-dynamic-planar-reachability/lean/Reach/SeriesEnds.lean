module
public import Reach.JunctionBand

@[expose] public section

/-! Adjacent serial nodes would give a crossing two-separation, as would adjacent parallel nodes. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem small_deleting [Listed V] {T : PredV V} (l : size T ≤ 2) (h : T x) :
    size (T ⊟ atom x) ≤ 1 := by
  have u := minus_size (atom_sub h)
  rw [atom_size] at u; omega

theorem pair_union_bound [Listed V] {P Q R : PredV V} (a : size P ≤ 2) (b : size Q ≤ 2)
    (l : P x) (m : Q x) (v : R ⊑ P ⋓ Q) (n : ¬ R x) : size R ≤ 2 := by
  have z : R ⊑ (P ⊟ atom x) ⋓ (Q ⊟ atom x) := fun y t =>
    let k : ¬atom x y := fun i => n ((show y = x from i) ▸ t)
    (v _ t).imp (fun p => ⟨p,k⟩) (fun q => ⟨q,k⟩)
  have s := z.size
  have h := inclusion (P ⊟ atom x) (Q ⊟ atom x)
  have t := small_deleting a l
  have u := small_deleting b m
  omega

variable [Listed E] [Listed V] {L M : PredV (PredV E)} (q : Node p J 2 L)
    (s : Node p J 2 M) (a : L A) (v : M (J ⊟ A))
include q s a v

theorem no_double_serial (r : joined p J 2) (l : serial (rim p J) L) (u : serial (rim p J) M) :
    False := by
  obtain ⟨x,h⟩ := nonzero (A:=rim p J A) (Nat.le_trans (by decide : 1 ≤ 2)
    (r _ (q.closed _ a).1.toSide))
  have g : rim p J (J ⊟ A) x := by rwa [rim_rev (q.le _ a)]
  obtain ⟨B,b,n,i⟩ := q.pin a h
  obtain ⟨C,c,m,j⟩ := s.pin v g
  have bound := neighbor_band q s a v b n c m
  have z : ¬rim p J (B ⋓ C) x := by
    rintro ⟨_,f,⟨y,t⟩,o⟩
    rcases series_star q l a b n.symm h i f ⟨y,o⟩ with w|w
    · rcases series_star s u v c m.symm g j f ⟨y,o⟩ with d|d
      · exact d.2 w
      exact t (.inr d)
    exact t (.inl w)
  exact Nat.not_le_of_lt bound (pair_union_bound (q.closed _ b).1.low (s.closed _ c).1.low
    i j border_union z)

end Reach.Sep
