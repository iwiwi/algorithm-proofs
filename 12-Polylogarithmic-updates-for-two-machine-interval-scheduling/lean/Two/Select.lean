module

public import Two.Edit

@[expose] public section

namespace Two

open Keys

def floorOut (P : Int) (f : Int → Int) (y : Int) := f (adj P f y)

/-- The two neighboring outputs, including both ends in case of equality. -/
def selected (P : Int) (f : Int → Int) (s : Keys) :=
  (transmit P (floorOut P f) s).union (transmit P (fun x => floorOut P f (x-1)) s)

variable {P w x y : Int} {f g : Int → Int} {s t : Keys}

theorem floor_circle (hp : 0 < P) (h : Circle P f) : Circle P (floorOut P f) :=
  (h.adjoint hp).cat h

theorem mem_selected (x : Int) :
    x ∈ selected P f s ↔ ∃ a ∈ s,
      floorOut P f a % P = x ∨ floorOut P f (a-1) % P = x := by
  simp only [selected,mem_union,transmit,mem_image]; grind

theorem selected_size (P : Int) (f : Int → Int) (s : Keys) :
    (selected P f s).size ≤ s.size+s.size :=
  Nat.le_trans (card_union ..) (Nat.add_le_add (transmit_size ..) (transmit_size ..))

theorem selected_inside (hp : 0 < P) (f : Int → Int) (s : Keys) :
    Inside P (selected P f s) := (transmit_inside hp _ _).union (transmit_inside hp _ _)

theorem selected_hit (h : x ∈ selected P f s) : ∃ y, f y % P = x := by
  obtain ⟨a,_,k|k⟩ := (mem_selected _).mp h
  · exact ⟨_,k⟩
  · exact ⟨_,k⟩

theorem selected_self (hp : 0 < P) (h : Circle P f)
    (e : f x % P ∈ s) : f x % P ∈ selected P f s :=
  (mem_selected _).mpr ⟨_,e,.inl (((floor_circle hp h).congr
    (Int.emod_emod ..)).trans (congrArg (·%P) (tip_eq hp h x)))⟩

end Two
