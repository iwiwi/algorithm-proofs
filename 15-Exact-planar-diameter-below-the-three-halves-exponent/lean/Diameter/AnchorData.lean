module

public import Diameter.FirstSite

@[expose] public section

namespace Diameter

open Names

variable {X U : Type} {b m k H : Nat} {f : X → Fin b → Int} {s : Sheets X m}
  {c : Cuts b m} {i : Fin m}

structure Small (f : X → Fin b → Int) (H : Nat) : Prop where
  low : ∀ x j, 0 ≤ f x j
  high : ∀ x j, f x j ≤ (H : Int)

theorem Small.more {M : Nat} (z : Small f H) (v : H ≤ M) : Small f M :=
  ⟨z.low,fun x j => Int.le_trans (z.high x j) (Int.ofNat_le.mpr v)⟩

theorem Small.pattern (z : Small f H) (h : (s i).Right (c.len i) (row c f i))
    {a : Nat} (b : a < (s i).count) (j : Nat) (lt : j < c.len i) :
    - (H : Int) ≤ (s i).value a j ∧ (s i).value a j ≤ (H : Int) := by
  obtain ⟨x,g⟩ := h.use _ b
  rw [g _ lt,delta,row,row]
  have := z.low x (c.col i j)
  have := z.high x (c.col i j)
  have := z.low x (c.col i 0)
  have := z.high x (c.col i 0)
  omega

namespace Cuts

open Envelope Window Minima Frame

def segment (c : Cuts b m) (i : Fin m) : Segment := ⟨0,c.lastIndex i,Nat.zero_le _⟩

theorem indexIn {j : Nat} : (c.segment i).In j ↔ j < c.len i := by
  have := c.endIndex i
  simp only [segment,Segment.In];omega

theorem score {y : Targets X} {w : Fin b → Int} {g : Nat → Int}
    (z : ∀ j, j < y.size → MinimumOn (row c f i (y.get j))
      (w ∘ c.col i) (c.segment i).In (g j)) : Scores c i y f w g := by
  intro j bound
  obtain ⟨⟨q,_,eq⟩,top⟩ := z j bound
  refine ⟨⟨c.col i q,c.col_mem ..,?_⟩,?_⟩
  · dsimp only; rw [Int.add_comm];exact eq
  intro x m
  have v := top (c.offset i x) (indexIn.mpr (c.offset_lt m))
  rw [row,Function.comp_apply,c.col_at m,Int.add_comm] at v
  exact v

namespace Frame

variable {y : Targets X} {S : Shared} {r : SheetRows} {xs : List X}
  {js : List Nat} {K : Segment} {w : Nat → Int} {g : Nat → Int}

structure Points (c : Cuts b m) (i : Fin m) (f : X → Fin b → Int)
    (y : Targets X) (S : Shared) (r : SheetRows) (H : Nat) : Prop where
  ang : Angular f
  sorted : ∀ j k, j < k → k < y.size → c.order i f (y.get j) (y.get k)
  size : r.count = y.size
  width : S.width = c.rest i
  pad : r.pad = 2*(Reward.span H : Int)
  room : 5*Reward.span H < 2^S.keyBits
  small : Small f H
  bonus : r.bonus.Bounds H

theorem Points.usable (v : Points c i f y S r H) (sub : js.Sublist (List.range r.count))
    (inside : ∀ j, K.In j → j < c.len i)
    (bounded : ∀ j, K.In j → -(H : Int) ≤ w j ∧ w j ≤ (H : Int))
    (norm : ∀ j, MinimumOn (row c f i (y.get j)) w K.In (g j)) :
    SheetRows.Usable S r (complement c i f y) js g := by
  refine ⟨sub,?_,?_,?_⟩
  · intro j m
    obtain ⟨z,h,e⟩ := (norm j).1
    have := v.small.low (y.get j) (c.col i z)
    have := v.small.high (y.get j) (c.col i z)
    have := bounded z h
    have := v.room
    rw [v.pad]
    rw [row] at e
    have := v.bonus.range j (d:=g j) (by omega) (by omega)
    omega
  · intro j _
    have := v.room
    have := Reward.span_ge H
    have := v.bonus.label j
    omega
  intro j _ l ml lt q z qz top
  rw [v.width] at top
  have b : l < y.size := v.size ▸ List.mem_range.mp (sub.subset ml)
  exact ordered_min v.ang (v.sorted _ _ lt b) inside (norm j) (norm l) qz top

variable {n : Nat} {d : Cuts b n}
  {v : X → Rope} {r₀ : Deck X} (a : Frame c d)
  (t : Sheets U n) {bon : Reward X}

theorem points (ang : Angular f) (ord : Listed c i f xs y) (room : 5*Reward.span H < 2^k) (small : Small f H)
    (bonus : bon.Bounds H) :
    Points c i f y (a.shared i t r₀ k).out (input v r₀ y bon (2*(Reward.span H : Int))) H :=
  ⟨ang,ord.sorted,rfl,rfl,rfl,room,small,bonus.along y.get⟩

end Frame
end Cuts
end Diameter
