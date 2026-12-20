module

public import Coord.Track

/-! # Completing the symbolic scan of an arbitrary network -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Supply

variable {n R : Nat} {net : Net n} {k : Nat} {c : CE n} {e : Edges R}
variable {w p q : Fin n} {a b : Code R} {r t : List (Plan n R)}

/-- Choose the leading wire of a block, turning it around when necessary. -/
theorem Track.select (h : Track net k e (t++r)) (hw : w ∈ layout r) :
    ∃ p a r', a ≠ (.null : Code R) ∧ Track net k e (t ++ ⟨w,p,a⟩::r') := by
  obtain ⟨⟨x,y,a⟩,ha,hs⟩ := List.mem_flatMap.mp hw
  obtain ⟨r₁,r₂,rfl⟩ := List.mem_iff_append.mp ha
  have h' := (h.perm (List.perm_middle.append_left t)).perm List.perm_middle
  change w ∈ a.face.slots x y at hs
  by_cases hx : w=x
  · subst x
    exact ⟨y,a,_,(fun he => by subst a; cases hs),h'.perm List.perm_middle.symm⟩
  cases a <;> simp [Port.face,Face.slots,hx] at hs
  subst y
  exact ⟨_,_,_,(by intro h; cases h),h'.turn.perm List.perm_middle.symm⟩

def Scanned (R : Nat) (net : Net n) : Prop := ∃ (k : Nat) (e : Edges R) (r : List (Plan n R)), Track net k e r

theorem Track.distinct (h : Track net k e (⟨c.lo,p,a⟩::⟨c.hi,q,b⟩::r))
    (ha : a ≠ .null) (hb : b ≠ .null) (hk : k<R) :
    Scanned R (net++[c]) := by
  by_cases he : a ≠ .done ∨ b ≠ .done
  · let v : Fin R := ⟨k,hk⟩
    obtain ⟨o,l,u,d,g,z,hs⟩ := Script.active v a b ha hb he
    exact ⟨_,_,_,h.step ha hb hs⟩
  · have ha' : a = .done := by grind
    have hb' : b = .done := by grind
    subst a b; exact ⟨_,_,_,h.settled⟩

theorem Scanned.step (hr : 16*n < R) (h : Scanned R net) (c : CE n) :
    Scanned R (net++[c]) := by
  obtain ⟨k,e,r,h⟩ := h
  have hk : k<R := by have := h.steps; omega
  by_cases hd : c.lo=c.hi
  · exact ⟨_,_,_,h.self hd⟩
  obtain ⟨p,a,r',ha,h'⟩ := Track.select (t:=[]) h (h.cover.mem_iff.mpr (List.mem_finRange c.lo))
  change Track net k e (⟨c.lo,p,a⟩::r') at h'
  have hh := h'.cover.mem_iff.mpr (List.mem_finRange c.hi)
  rw [layout_cons,List.mem_append] at hh
  rcases hh with hs|hs
  · cases a <;> simp [Port.face,Face.slots,Ne.symm hd] at hs
    subst p; exact ⟨_,_,_,h'.siblings hd⟩
  · obtain ⟨q,b,r'',hb,h''⟩ := Track.select (t:=[⟨c.lo,p,a⟩]) h' hs
    exact Track.distinct h'' ha hb hk

def start (R : Nat) (l : List (Fin n)) : List (Plan n R) :=
  l.map (fun w => ⟨w,w,.free⟩)
def actual (R : Nat) (l : List (Fin n)) : List (Live n (10*R)) :=
  l.map (fun w => ⟨w,w,.free⟩)

theorem start_layout (R : Nat) (l : List (Fin n)) : layout (start R l) = l := by
  induction l with
  | nil => rfl
  | cons w l ih => exact congrArg (List.cons w) ih

theorem start_route (R : Nat) (l : List (Fin n)) : Routed [] (start R l) := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨fun t _ => Path.start _ _, fun j he => by cases he⟩

theorem start_steps (R : Nat) (l : List (Fin n)) :
    ntotal (fun a => fuel a.t) (start R l) = 16*l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change 16 + ntotal _ (start R l) = _
    rw [ih,List.length_cons]; omega

theorem start_stubs (i : Fin R) (l : List (Fin n)) :
    ntotal (fun a => stub i a.t) (start R l) = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change 0 + ntotal _ (start R l) = 0
    rw [ih]

theorem start_fill (l : List (Fin n)) {f : Paint R} {s : List (Request (10*R))}
    (h : Orders f (scope R 0) (start R l) s) :
    Fills f (scope R 0) (start R l) s (actual R l) := by
  induction l generalizing s with
  | nil => cases h; exact .nil
  | cons w l ih =>
    obtain ⟨q,s',rfl,hq,hs⟩ := h.take
    change q = none at hq; subst q
    exact .cons .free (ih hs)

theorem start_reach (f : Paint R) (n : Nat) :
    Reach [] (actual R (List.finRange n)) (fun d => spent f d 0 []) := by
  refine ⟨fun _ => 0,fun x y _ => ⟨y,rfl,?_⟩,fun d => ?_⟩
  · simp only [dues,actual,rsum_map,Cell.debt,sumListRat_const,collisions]
    grind
  · simp only [capital,actual,rsum_map,Cell.value,Cell.price,Cell.reserve,
      sumListRat_const,List.length_finRange,E_same d.isLaw,spent_zero]
    grind

theorem Scanned.empty (R n : Nat) : Scanned R ([] : Net n) := by
  refine ⟨0,[],start R (List.finRange n),(by rw [start_layout]),start_route _ _,?_,?_,?_⟩
  · rw [start_steps,List.length_finRange,Nat.zero_add]; exact Nat.le_refl _
  · intro i; rw [start_stubs]; simp [Pieces.ends]
  · intro f s hs; exact ⟨_,start_fill _ hs,start_reach _ _⟩

theorem Scanned.append (hr : 16*n < R) (net : Net n) (h : Scanned R net) (l : Net n) :
    Scanned R (net++l) := by
  induction l generalizing net with
  | nil => simpa using h
  | cons c l ih =>
    have := ih _ (h.step hr c)
    simpa using this

theorem scan (hr : 16*n < R) (net : Net n) : Scanned R net :=
  Scanned.append hr [] (.empty R n) net

end Coordinated
