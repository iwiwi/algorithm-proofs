module

public import Diameter.Angular

@[expose] public section

namespace Diameter.Cuts

open Planar.QCircuit Envelope Names

variable {X : Type} {b m k : Nat} {B : Book} {v : X → Rope}
  {f : X → Fin b → Int} (c : Cuts b m) (i : Fin m)

def rise (f : X → Fin b → Int) (x : X) := f x (c.hi i)-f x (c.lo i)

def offsetRow (f : X → Fin b → Int) (x : X) (k : Nat) :=
  f x (c.after i k) - f x (c.hi i)

def order (f : X → Fin b → Int) :=
  Order (c.rise i f) (c.offsetRow i f) (c.rest i)

def lastIndex := c.len i - 1

theorem endIndex : c.lastIndex i+1 = c.len i := by
  have := c.pos_len i; unfold lastIndex;omega

theorem endSite : c.col i (c.lastIndex i) = c.hi i := by
  apply Fin.ext
  have h := c.endIndex i
  rw [c.col_num i (by omega)]
  have := c.last i
  unfold len at *
  omega

theorem spinFirst (f : X → Fin b → Int) (x : X) : c.spin i f x 0 = f x (c.lo i) := by
  rw [c.spin_at i f x 0 (c.pos_len i),c.col_first]

theorem spinLast (f : X → Fin b → Int) (x : X) :
    c.spin i f x (c.lastIndex i) = f x (c.hi i) := by
  rw [c.spin_at i f x (c.lastIndex i) (by have := c.endIndex i;omega),c.endSite]

variable {c i} {x y : X}

theorem before (o : c.order i f x y) :
    Before (diff (c.spin i f) x y) (c.lastIndex i) b := by
  have v : Order (slope (c.spin i f) (c.lastIndex i))
      (relative (c.spin i f) (c.lastIndex i)) (c.rest i) x y := by
    simp only [Order,slope,c.spinFirst,c.spinLast]
    rcases o with e|⟨e,l⟩
    · exact .inl e
    refine .inr ⟨e,?_⟩
    intro j lo hi same
    simp only [relative,c.endIndex,c.spinLast] at same ⊢
    rw [c.spin_after i f _ _ hi,c.spin_after i f _ _ hi]
    apply l _ lo hi
    intro w a b
    have h := same w a b
    rw [c.spin_after i f _ _ (Nat.lt_trans b hi),c.spin_after i f _ _ (Nat.lt_trans b hi)] at h
    exact h
  have := v.before
  rwa [c.endIndex,c.arity] at this

theorem ordered_min (g : Angular f) (ord : c.order i f x y) {K : Nat → Prop} {w : Nat → Int}
    {p q : Int} (inside : ∀ j, K j → j < c.len i)
    (left : MinimumOn (row c f i x) w K p) (right : MinimumOn (row c f i y) w K q)
    {j l : Nat} (jl : j < l) (endp : l < c.rest i) :
    f x (c.after i j) - p < f y (c.after i j) - q →
    f x (c.after i l) - p ≤ f y (c.after i l) - q := by
  have e := c.endIndex i
  have b := c.arity i
  have pull {x : X} {h : Int} (u : MinimumOn (row c f i x) w K h) :
      MinimumOn (c.spin i f x) w K h := by
    obtain ⟨⟨t,m,eq⟩,v⟩ := u
    exact ⟨⟨t,m,by rw [spin_at _ _ _ _ _ (inside _ m)];exact eq⟩,fun j z => by
      rw [spin_at _ _ _ _ _ (inside _ z)]; exact v _ z⟩
  have br := minimum_brackets (r:=c.lastIndex i)
    (fun j hj => by have := inside j hj;omega) (pull left) (pull right)
  have v := ordered_crossing (c.spin_angular i g x y) (before ord) br
    (j:=c.len i+j) (k:=c.len i+l) (by omega) (by omega) (by omega)
  simp only [diff,spin_after c i f _ j (Nat.lt_trans jl endp),spin_after c i f _ l endp] at v
  omega

theorem ordered_best (g : Angular f) (ord : c.order i f x y) {w : Fin b → Int}
    {p q : Int} (left : BestIn c i (fun j => w j + f x j) p)
    (right : BestIn c i (fun j => w j + f y j) q)
    {j l : Nat} (jl : j < l) (endp : l < c.rest i) :
    f x (c.after i j) - p < f y (c.after i j) - q →
    f x (c.after i l) - p ≤ f y (c.after i l) - q := by
  have full {x : X} {p : Int} (u : BestIn c i (fun j => w j + f x j) p) :
      MinimumOn (row c f i x) (w ∘ c.col i) (· < c.len i) p := by
    obtain ⟨⟨t,m,v⟩,d⟩ := u
    refine ⟨⟨c.offset i t,c.offset_lt m,?_⟩,fun j _ => ?_⟩
    · rw [row,Function.comp_apply,c.col_at m,Int.add_comm];exact v
    rw [row,Function.comp_apply,Int.add_comm]
    exact d _ (c.col_mem ..)
  exact ordered_min g ord (fun _ h => h) (full left) (full right) jl endp

end Diameter.Cuts
