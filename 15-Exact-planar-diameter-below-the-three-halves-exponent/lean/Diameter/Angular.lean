module

public import Diameter.NeighborPass

@[expose] public section

/-!
# Starting the cyclic distance order at any block
-/

namespace Diameter

variable {b m : Nat}

theorem Nonalternating.pull {d e : Nat → Int} (p : Nonalternating d m) (u : Nat → Nat)
    (lt : ∀ i, i < b → u i < m) (le : ∀ i j, i ≤ j → j < b → u i ≤ u j)
    (eq : ∀ i, i < b → e i = d (u i)) : Nonalternating e b := by
  intro i j k l ij jk kl endp h
  rw [eq i (by omega),eq j (by omega),eq k (by omega),eq l endp]
  exact p _ _ _ _ (le _ _ ij (by omega)) (le _ _ jk (by omega)) (le _ _ kl endp) (lt _ endp) h

def roll (b a x : Nat) := if a+x < b then a+x else a+x-b

theorem Nonalternating.roll {d : Nat → Int} (p : Nonalternating d b) {s : Nat} (h : s < b) :
    Nonalternating (fun j => d (Diameter.roll b s j)) b := by
  intro i j k l ij jk kl lb t
  dsimp only [Diameter.roll]
  by_cases l₀ : s+l < b
  · rw [ite_eq_left l₀,ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
    exact p _ _ _ _ (by omega) (by omega) (by omega) l₀ _
  rw [ite_eq_right l₀]
  by_cases k₀ : s+k < b
  · rw [ite_eq_left k₀,ite_eq_left (by omega),ite_eq_left (by omega)]
    have := p (s+l-b) (s+i) (s+j) (s+k) (by omega) (by omega) (by omega) k₀ t
    omega
  rw [ite_eq_right k₀]
  by_cases j₀ : s+j < b
  · rw [ite_eq_left j₀,ite_eq_left (by omega)]
    have := p (s+k-b) (s+l-b) (s+i) (s+j) (by omega) (by omega) (by omega) j₀ t
    omega
  rw [ite_eq_right j₀]
  by_cases i₀ : s+i < b
  · rw [ite_eq_left i₀]
    have := p (s+j-b) (s+k-b) (s+l-b) (s+i) (by omega) (by omega) (by omega) i₀ t
    omega
  rw [ite_eq_right i₀]
  exact p _ _ _ _ (by omega) (by omega) (by omega) (by omega) _

variable {X Y F U : Type} {f : U → Fin b → Int}

def lifted (f : U → Fin b → Int) (x : U) (i : Nat) :=
  if h : i < b then f x ⟨i,h⟩ else 0

theorem lifted_fin (f : U → Fin b → Int) (x : U) (i : Fin b) : lifted f x i.val = f x i :=
  dite_eq_left i.isLt

def Angular (f : U → Fin b → Int) := ∀ x y, Nonalternating (diff (lifted f) x y) b

namespace Opening.Panel

open Planar.QCircuit

variable {G : Layout X Y} {u : Patch G} {face : Y → F} {n h z k : Nat}
  {r : Gallery u face n} {p : u.p.F} {o : Origin G} (l : Panel r o p k)

theorem angular (S : G.Sphere face n h z) (y : U → r.V p) : Angular (l.rows y) := by
  have T := Gallery.sphere S r l.sectionAt
  obtain ⟨δ,v⟩ := (reachable T.toValid (r.edge o)).matrix (by
    rintro _ _ _ ⟨d,_,_,rfl⟩;exact positive o.pos d.val)
  let R := l.rim.listing r.parts.ok
  intro x w
  have hi : 0 < l.sites.b ∨ l.sites.b = 0 := by omega
  rcases hi with pos|empty
  · let key j := l.rim.rank (l.sites.ix.val (Fan.point pos j))
    refine (facial T v (drawn T.toValid _) R (y x) (y w)).pull key
      (fun j _ => l.rim.small _) ?_ ?_
    · intro i j ij top
      apply l.place.mono
      rwa [Fan.point_ok _ _ (by omega),Fan.point_ok _ _ top]
    intro j hj
    change l.sites.b > j at hj
    let t : Fin l.sites.b := ⟨j,hj⟩
    have e : Fan.point pos j = t := Fin.ext (Fan.point_ok _ _ hj)
    simp only [diff,lifted,dite_eq_left hj,key,R,e,l.rim.point]
    congr 1 <;> exact (l.shortest _ _).agree (v _ _)
  intro _ _ _ _ _ _ _ ub
  omega

end Opening.Panel

namespace Cuts

variable (c : Cuts b m) (i : Fin m)

def spin (f : U → Fin b → Int) (x : U) (j : Nat) :=
  lifted f x (roll b (c.lo i).val j)

theorem spin_angular (g : Angular f) (x y : U) : Nonalternating (diff (c.spin i f) x y) b :=
  (g x y).roll (c.lo i).isLt

theorem spin_at (f : U → Fin b → Int) (x : U) (j : Nat) (h : j < c.len i) :
    c.spin i f x j = f x (c.col i j) := by
  have eq := c.col_num i h
  have lt := (c.col i j).isLt
  rw [spin,roll,ite_eq_left (by omega),←eq,lifted_fin]

theorem spin_after (f : U → Fin b → Int) (x : U) (j : Nat) (h : j < c.rest i) :
    c.spin i f x (c.len i+j) = f x (c.after i j) := by
  have eq : (c.lo i).val+(c.len i+j) = c.stop i+j := by
    have := c.range i;unfold len;omega
  have k := c.extents i
  rw [spin,roll,eq,after]
  split
  · rw [lifted,dite_eq_left (by omega)]
  rw [dite_eq_left (by omega),lifted,dite_eq_left (by omega)]

end Cuts
end Diameter
