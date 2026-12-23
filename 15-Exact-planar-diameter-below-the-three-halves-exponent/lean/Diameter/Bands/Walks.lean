module

public import Diameter.Bands.Chain
public import Diameter.Voronoi

@[expose] public section

/-!
# Shortest walks after changing the scales

Nonoptimal arcs may fall outside all the bands. Their new lengths
still upper-bound the transformed endpoint distances. Each optimal
walk has only tight arcs and tight suffixes.
-/

namespace Diameter.Bands

variable {X : Type} {G H : Graph X} {δ σ : X → X → Int}
  {ss : Scales} {x y : X} {c : Int}

def Relabel (ss : Scales) (G H : Graph X) :=
  ∀ x y a, H x y a ↔ ∃ c, G x y c ∧ a = (encode ss c).out

theorem transported (h : Valid ss) (m : Realizes G δ)
    (t : ∀ x y, Aligned ss (δ x y) (σ x y))
    (r : Relabel ss G H) : Realizes H σ := by
  have self (x : X) : σ x x = 0 := by
    rw [← (encDec h (t x x)).1,m.self,(encDec h (aligned0 h)).1]
  have lo {x y c} (q : Walk H x y c) : σ x y ≤ c := by
    induction q with
    | nil => exact Int.le_of_eq (self _)
    | @step x y z a b e _ ih =>
      obtain ⟨w,f,rfl⟩ := (r _ _ _).mp e
      have g := (triangle h (t x z) (t x y) (t y z)).1.mp
        ((m x z).2 _ ((m x y).1.append (m y z).1))
      have s := mono h ((m x y).2 _ (.one f))
      rw [(encDec h (t x y)).1] at s
      omega
  have hi {x y c} (q : Walk G x y c) (tight : δ x y = c) : Walk H x y (σ x y) := by
    induction q with
    | nil => rw [self]; exact .nil _
    | @step x y z a b e q ih =>
      have i := (m x y).2 _ (.one e)
      have j := (m y z).2 _ q
      have k := (m x z).2 _ ((m x y).1.append (m y z).1)
      have eq : δ x y = a := by omega
      have arc : H x y (σ x y) :=
        (r _ _ _).mpr ⟨a,e,by rw [← eq,(encDec h (t x y)).1]⟩
      rw [(triangle h (t x z) (t x y) (t y z)).2.mp (by omega)]
      exact .step arc (ih (by omega))
  exact fun x y => ⟨hi (m x y).1 rfl,fun _ q => lo q⟩

theorem attained (m : Realizes H σ) (e : Shortest H x y c) : σ x y = c :=
  Int.le_antisymm ((m x y).2 c e.1) (e.2 _ (m x y).1)

theorem restore_ecc (h : Valid ss) (m : Realizes G δ) (u : Realizes H σ)
    (t : ∀ x y, Aligned ss (δ x y) (σ x y)) (v : IsEccentricity H x c) :
    IsEccentricity G x (decode ss c).out := by
  obtain ⟨a,y,b⟩ := v
  rw [← attained u b,(encDec h (t x y)).2]
  refine ⟨fun z => ⟨_,(m x z).1,?_⟩,y,m x y⟩
  obtain ⟨d,g,r⟩ := a z
  exact (order h (t x z) (t x y)).mpr
    (Int.le_trans ((u x z).2 d g) (by rwa [attained u b]))

theorem restore {n : Nat} {G H : Graph (Fin n)} {δ σ : Fin n → Fin n → Int}
    {xs : List Int} (h : Valid ss) (m : Realizes G δ) (u : Realizes H σ)
    (t : ∀ x y, Aligned ss (δ x y) (σ x y)) (v : IsReport H c xs) :
    IsReport G (decode ss c).out (xs.map (fun a => (decode ss a).out)) := by
  rcases v with ⟨_,_,x,y,a⟩ | ⟨_,⟨a,x,y,b⟩,f,rfl,e⟩
  · exact (a _ (u x y).1).elim
  have bound (i j : Fin n) : δ i j ≤ δ x y := by
    obtain ⟨d,g,r⟩ := a i j
    exact (order h (t i j) (t x y)).mpr
      (Int.le_trans ((u i j).2 d g) (by rwa [attained u b]))
  rw [← attained u b,(encDec h (t x y)).2,List.map_ofFn]
  have s := bound x x
  rw [m.self] at s
  exact .inr ⟨s,⟨fun i j => ⟨_,(m i j).1,bound i j⟩,x,y,m x y⟩,_,rfl,
    fun i => restore_ecc h m u t (e i)⟩

end Diameter.Bands
