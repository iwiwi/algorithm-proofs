module
public import Reach.WorkTally

@[expose] public section

/-! A station needs the resident plan and a real class. Its output bounds hold independently of the edit mask. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}
variable {a b c h R : I → Nat} {f : I → Signal Nat} {D : I → Tree Plan}
  {w : I → Plan} {t : I → Ref}
noncomputable section

structure Station (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags) (R k i : I → Nat) : Prop where
  good : ∀ x, Ready (S x) (T x) (R x)
  live : ∀ x, present (S x) (T x) (k x) (i x)
  data : Quick Γ (fun x => record (S x) (T x) (k x) (i x))

theorem reference {S T k i} {t : Ref} (m : t ∈ (record S T k i).2.2) : t.1 ∈ children S T k i := by
  rw [←refs]; exact List.mem_map.mpr ⟨_,m,rfl⟩

namespace Station
variable (q : Station Γ S T R k i)
include q

theorem get (p : Link Γ Δ π) :
    Station Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j))
      (fun j => k (π j)) (fun j => i (π j)) :=
  ⟨fun _ => q.good _,fun _ => q.live _,p.get q.data⟩

theorem seats : Quick Γ (fun x => Bay.seatsOf (page (S x) (T x) (k x) (i x))) :=
  q.data.first

theorem refs_few : Few Γ (fun x => (record (S x) (T x) (k x) (i x)).2.2) := by
  refine ⟨q.data.second.second,(tinyConst _ 2).ofLe ?_⟩
  intro x
  simpa only [←refs,List.length_map] using (q.good _).small (q.live x)

theorem few : Few Γ (fun x => children (S x) (T x) (k x) (i x)) := by
  have h := q.refs_few.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ v => v.first)
  simp only [refs] at h; exact h

theorem built (f : I → Signal Nat) :
    bounded Γ.size (fun x => build (S x) (T x) (f x) (k x) (i x)) ∧
    Soft Γ (fun x => Sweeps.length (build (S x) (T x) (f x) (k x) (i x)))
      (fun x => border (S x) (T x) (k x) (i x)) := by
  have h x := (q.good x).canonical (q.live x) (f x)
  let G x := (h x).choose
  let B x := (h x).choose_spec.choose
  have u := Weld.merge_words (G:=G) (T:=B) (S:=fun x => page (S x) (T x) (k x) (i x))
    (B:=fun x => job (S x) (T x) (f x) (k x) (i x)) (f:=f) q.seats
    (fun x => (h x).choose_spec.choose_spec)
  simp only [unfold_build]
  exact ⟨u.1,u.2.boost (fun x => (q.good x).fit (q.live x))⟩
end Station

end

end Reach.Rails
