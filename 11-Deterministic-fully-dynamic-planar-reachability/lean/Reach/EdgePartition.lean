module
public import Reach.PrimeShape

@[expose] public section

/-! Finite families of edge sets and disjoint partitions of active edges. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem domains (l : List E) :
    ∃ w : List (PredV E), ∀ A : PredV E, ∃ B, B ∈ w ∧ ∀ e, e ∈ l → (A e ↔ B e) := by
  induction l with
  | nil => exact ⟨[fun _ => False],fun _ => ⟨_,.head _,by simp⟩⟩
  | cons e l ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨w.map (fun B => atom e ⋓ B) ++ w.map (fun B => B ⊟ atom e),?_⟩
    intro A
    obtain ⟨B,m,u⟩ := h A
    by_cases t : A e
    · refine ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨B,m,rfl⟩)),?_⟩
      intro f n
      by_cases q : f=e
      · subst f; exact iff_of_true t (.inl rfl)
      exact (u f ((List.mem_cons.mp n).resolve_left q)).trans (or_iff_right q).symm
    refine ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨B,m,rfl⟩)),?_⟩
    intro f n
    by_cases q : f=e
    · subst f; exact iff_of_false t (fun h => h.2 rfl)
    exact (u f ((List.mem_cons.mp n).resolve_left q)).trans (and_iff_left q).symm

instance listedFamily [Listed E] : Listed (PredV E) := by
  obtain ⟨w,h⟩ := domains (enum E)
  apply of_cover w; intro A
  obtain ⟨B,m,u⟩ := h A
  have q : A = B := funext (fun e => propext (u _ (all e)))
  rwa [q]

def expand (L : PredV (PredV E)) : PredV E := fun e => ∃ A, L A ∧ A e
def project (L : PredV (PredV E)) (B : PredV E) : PredV (PredV E) :=
  fun A => L A ∧ A ⊑ B

structure Partition (J : PredV E) (L : PredV (PredV E)) : Prop where
  le : ∀ A, L A → A ⊑ J
  each : ∀ A, L A → filled A
  cover : J ⊑ expand L
  unique : ∀ A B e, L A → L B → A e → B e → A = B

variable {L M N : PredV (PredV E)}

theorem expand_mono (u : L ⊑ M) : expand L ⊑ expand M := by
  rintro e ⟨A,h,t⟩
  exact ⟨_,u _ h,t⟩

theorem expand_join : expand (L ⋓ M) = expand L ⋓ expand M := by
  funext e; apply propext
  constructor
  · rintro ⟨A,h,t⟩
    exact h.imp (fun l => ⟨_,l,t⟩) (fun m => ⟨_,m,t⟩)
  rintro (⟨A,l,t⟩|⟨A,m,t⟩)
  · exact ⟨_,.inl l,t⟩
  exact ⟨_,.inr m,t⟩

theorem expand_atom (A : PredV E) : expand (atom A) = A := by
  funext e; apply propext
  refine ⟨?_,fun t => ⟨A,rfl,t⟩⟩
  rintro ⟨B,h,t⟩
  exact (show B = A from h) ▸ t

theorem expand_of (v : L A) : A ⊑ expand L := fun _ m => ⟨_,v,m⟩
theorem expand_filled (u : filled (expand L)) : filled L := by
  obtain ⟨_,B,h,_⟩ := u
  exact ⟨_,h⟩

end Reach.Sep
