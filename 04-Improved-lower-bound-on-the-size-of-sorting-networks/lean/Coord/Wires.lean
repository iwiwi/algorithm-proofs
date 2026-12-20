module

public import Coord.Dispatch

/-! # Blocks at a network boundary and their wire sets -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

/-- The tag determines whether zero, one or two wire fields are in use. -/
structure Block (n : Nat) (α : Type) where
  w : Fin n
  p : Fin n
  t : α

abbrev Plan (n R : Nat) := Block n (Code R)
abbrev Live (n S : Nat) := Block n (Cell S)
abbrev Bits (n : Nat) := Fin n → Bool

variable {n R S : Nat} {α β : Type}

def Face.slots (w p : Fin n) : Face → List (Fin n)
  | .null => []
  | .pair _ => [w,p]
  | _ => [w]

def sites (a : Plan n R) := a.t.face.slots a.w a.p
def wires (a : Live n S) := a.t.face.slots a.w a.p
def layout (l : List (Plan n R)) := l.flatMap sites
def footprint (l : List (Live n S)) := l.flatMap wires

theorem layout_cons (w p : Fin n) (a : Code R) (l : List (Plan n R)) :
    layout (⟨w,p,a⟩::l) = a.face.slots w p ++ layout l := by
  simp only [layout,List.flatMap_cons,sites]

theorem footprint_cons (w p : Fin n) (a : Cell S) (l : List (Live n S)) :
    footprint (⟨w,p,a⟩::l) = a.face.slots w p ++ footprint l := by
  simp only [footprint,List.flatMap_cons,wires]

theorem flat_perm {a b : List α} (f : α → List β) (h : a.Perm b) :
    (a.flatMap f).Perm (b.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Face.slots_flip (w p : Fin n) (a : Face) (o : Bool) :
    (a.flip o).slots w p = a.slots w p := by cases a <;> rfl

theorem Face.live {a : Code R} (hn : a ≠ .null) : a.face ≠ .null := by
  cases a <;> simp_all [Port.face]

theorem Face.starts {a : Face} (h : a ≠ .null) (w p : Fin n) : w ∈ a.slots w p := by
  cases a <;> simp_all [slots]

theorem Face.single {a : Face} (w p : Fin n) (h : w ∈ a.slots w p) : a ≠ .null := by
  intro he; subst he; cases h

theorem Face.side.slots {a d : Face} (h : side a d) (hn : a ≠ .null) (w p : Fin n) :
    a.slots w p = w :: d.slots p p := by
  cases a <;> simp_all [Face.side,Face.slots]
  rcases h with rfl|rfl <;> rfl

theorem Face.middle.slots {a b l u : Face} (h : middle a b l u) (w v : Fin n) :
    l.slots w v ++ u.slots v w = [w,v] := by
  rcases h with ⟨rfl,rfl,_,_⟩ | ⟨rfl|⟨rfl,_⟩,rfl|⟨rfl,_⟩⟩ <;> rfl

def left (c : CE n) (o : Bool) := orient o c.lo c.hi
def right (c : CE n) (o : Bool) := orient o c.hi c.lo

theorem outputs (c : CE n) (o : Bool) (p q : Fin n) {a b l u d g : Face}
    (ha : a ≠ .null) (hb : b ≠ .null) (h : Face.Fits (a.flip o) (b.flip o) l u d g) :
    ((l.flip o).slots (left c o) (right c o) ++
      ((u.flip o).slots (right c o) (left c o) ++
      ((d.flip o).slots p p ++ ((g.flip o).slots q q ++ ([] : List (Fin n)))))).Perm
      (a.slots c.lo p ++ b.slots c.hi q) := by
  have ha' : a.flip o ≠ .null := by cases a <;> simp_all [Face.flip]
  have hb' : b.flip o ≠ .null := by cases b <;> simp_all [Face.flip]
  have hs := h.first.slots ha' c.lo p
  have ht := h.second.slots hb' c.hi q
  rw [Face.slots_flip] at hs ht
  simp only [Face.slots_flip,List.append_nil,← List.append_assoc,h.main.slots,hs,ht]
  have hx : ([left c o,right c o]).Perm [c.lo,c.hi] := by
    cases o
    · exact .refl _
    · exact .swap _ _ _
  apply (hx.append_right _ |>.append_right _).trans
  simp only [List.cons_append,List.nil_append]
  exact .cons _ List.perm_middle.symm

def Away (c : CE n) (w : Fin n) := w ≠ c.lo ∧ w ≠ c.hi

structure Clear (c : CE n) (p q : Fin n) (a b : Face) (tail : List (Fin n)) : Prop where
  diff : c.lo ≠ c.hi
  p_free : ∀ h, a = .pair h → Away c p
  q_free : ∀ h, b = .pair h → Away c q
  rest : ∀ w ∈ tail, Away c w

theorem separate_slots (c : CE n) (p q : Fin n) (a b : Face) (t : List (Fin n))
    (ha : a ≠ .null) (hb : b ≠ .null)
    (h : (a.slots c.lo p ++ (b.slots c.hi q ++ t)).Nodup) :
    Clear c p q a b t := by
  have hu := Face.starts ha c.lo p
  have hv := Face.starts hb c.hi q
  obtain ⟨hu',ht,h1⟩ := List.nodup_append.mp h
  obtain ⟨hv',_,h2⟩ := List.nodup_append.mp ht
  have h3 := fun x hx => h1 x hx c.hi (List.mem_append.mpr (.inl hv))
  refine ⟨h3 _ hu,?_,?_,?_⟩
  · rintro j rfl
    simp only [Face.slots,List.nodup_cons,List.mem_singleton] at hu'
    exact ⟨Ne.symm hu'.1,h3 _ (by simp [Face.slots])⟩
  · rintro j rfl
    simp only [Face.slots,List.nodup_cons,List.mem_singleton] at hv'
    exact ⟨Ne.symm (h1 _ hu _ (List.mem_append.mpr (.inl (by simp [Face.slots])))),Ne.symm hv'.1⟩
  · exact fun w hw => ⟨Ne.symm (h1 _ hu _ (List.mem_append.mpr (.inr hw))),Ne.symm (h2 _ hv _ hw)⟩

end Coordinated
