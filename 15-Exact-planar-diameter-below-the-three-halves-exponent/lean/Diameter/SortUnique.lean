module

public import Diameter.Catalogue
public import Diameter.Runs

@[expose] public section

namespace Diameter.Sort

variable {X : Type} (key : X → Nat) (xs : List X)

def numbers : Compare X := fun x y => ⟨decide (key x ≤ key y),12⟩

theorem ordered : Ordered (numbers key) (fun x y => key x ≤ key y) xs 12 where
  total _ _ _ _ := Nat.le_total ..
  trans _ _ _ _ _ _ := Nat.le_trans
  correct _ _ _ _ := ⟨decide_eq_true_iff,Nat.le_refl _⟩

def unique : Meter (List X) :=
  let t := Runs.name (numbers key) xs
  ⟨t.out.map Prod.fst,t.work+2*xs.length+1⟩

def rate (n : Nat) := budget 12 (depth n)+18

theorem rate_mono {a b : Nat} (l : a ≤ b) : rate a ≤ rate b :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (depth_mono l)) _) _

theorem unique_spec (one : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → x = y) :
    let t := unique key xs
    (∀ x, x ∈ t.out ↔ x ∈ xs) ∧ t.out.Pairwise (fun x y => key x < key y) ∧
    t.out.length ≤ xs.length ∧ t.work ≤ 5+rate xs.length*xs.length := by
  obtain ⟨ys,perm,s,w⟩ := Runs.name_spec (ordered key xs)
  have sub (x : X) (e : x ∈ (unique key xs).out) : x ∈ xs := perm.subset (s.reps e)
  have ord : (unique key xs).out.Pairwise (fun x y => key x < key y) := by
    simp only [unique,List.pairwise_map]
    exact s.order.imp fun h => Nat.lt_of_not_ge h.2
  have nd : (unique key xs).out.Nodup := ord.imp (fun h e => Nat.ne_of_lt h (congrArg key e))
  refine ⟨fun x => ⟨sub x,?_⟩,ord,Planar.QCircuit.le_subset nd (fun {_} => sub _),?_⟩
  · intro hx
    obtain ⟨y,hy,l,r⟩ := s.cover (fun _ _ => Nat.le_refl _) (perm.symm.subset hx)
    exact (one _ hx _ (sub y hy) (Nat.le_antisymm l r)).symm ▸ hy
  dsimp only [unique,rate]
  rw [Nat.add_mul,Nat.add_mul] at w
  rw [Nat.add_mul]
  omega

end Diameter.Sort
