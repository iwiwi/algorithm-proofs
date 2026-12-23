module

public import Diameter.ThreeDarts

@[expose] public section

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {G : Graph V} {s x : V} {a : Int} {n M : Nat}

/-- There is a bounded-cost path to any reachable vertex. Repeated
visits can be discarded as we extend the set of visited vertices. -/
theorem Walk.bounded (p : Walk G s x a) (I : Index V n)
    (cap : ∀ u v d, G u v d → d ≤ (M : Int)) :
    ∃ c, Walk G s x c ∧ c ≤ (n*M : Nat) := by
  let P (v : V) (_ : Int) := ∃ xs : List V, xs.Nodup ∧ v ∈ xs ∧
    ∀ y ∈ xs, ∃ c, Walk G s y c ∧ c ≤ (xs.length*M : Nat)
  have t : P x a := by
    apply p.snoc_induction P
    · refine ⟨[s],by simp,by simp,?_⟩
      intro y m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨0,.nil _,Int.natCast_nonneg _⟩
    rintro u v b d ⟨xs,nd,m,h⟩ e
    by_cases r : v ∈ xs
    · exact ⟨xs,nd,r,h⟩
    refine ⟨v::xs,List.nodup_cons.mpr ⟨r,nd⟩,.head _,?_⟩
    intro y hit
    rw [List.length_cons,Nat.succ_mul]
    rcases List.mem_cons.mp hit with rfl|l
    · obtain ⟨c,q,k⟩ := h u m
      have := cap _ _ _ e
      exact ⟨_,q.append (.one e),by omega⟩
    obtain ⟨c,q,k⟩ := h y l
    exact ⟨c,q,by omega⟩
  obtain ⟨xs,nd,m,h⟩ := t
  have l := le_subset (ys:=I.list) nd (fun {_} _ => I.all _)
  rw [I.length] at l
  obtain ⟨c,q,k⟩ := h x m
  exact ⟨c,q,Int.le_trans k (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ l))⟩

theorem Shortest.bounded (p : Shortest G s x a) (I : Index V n)
    (cap : ∀ u v d, G u v d → d ≤ (M : Int)) : a ≤ (n*M : Nat) := by
  obtain ⟨d,q,u⟩ := p.1.bounded I cap
  exact Int.le_trans (p.2 _ q) u

theorem Realizes.bounded {δ : V → V → Int} (p : Realizes G δ) (I : Index V n)
    (cap : ∀ u v d, G u v d → d ≤ (M : Int)) (x y : V) : δ x y ≤ (n*M : Nat) :=
  (p x y).bounded I cap

theorem drawn {A : Layout V D} {face : D → F} (S : A.Valid face) (w : D → Int) :
    Drawn (Multiple.network A w) A := by
  rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
  exact ⟨A.rev d,rfl,by rw [Layout.End,S.dual]⟩

namespace Graded

variable {A : Layout V D} {o : Origin A} {H : V → Nat} {W : Nat} (p : Graded o W H)
include p

theorem genuine (x y c) (e : o.original x y c) : c ≤ (W : Int) := by
  obtain ⟨d,a,_,_,_,rfl⟩ := e
  exact p.small _ a

end Graded
end Diameter
