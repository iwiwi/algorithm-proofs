module
public import Reach.InstallOrder

@[expose] public section

/-! Reversing the list changes the origin of each outgoing gap to
the old successor. This keeps the odd gap at the closing position. -/
namespace Reach.Tape
open Flux Words
variable {X E J : Type} {x : X} {l : List X} {f : X → X}
    {u : E → J} {k : List (List E)} {v : Signal J} {t : Signal E}

theorem signed_map (h : Seam k t) (q : ∀ w, w ∈ k → ∀ e, e ∈ w → v (u e) = t e) :
    Seam (k.map (List.map u)) v := by
  obtain ⟨a,w,rfl,z,b⟩ := h
  rw [List.map_append]
  refine ⟨_,_,rfl,?_,(mapped (q w (by simp))).trans b⟩
  rintro _ m
  obtain ⟨y,r,rfl⟩ := List.mem_map.mp m
  exact (mapped (q y (List.mem_append.mpr (.inl r)))).trans (z y r)

theorem flip_gaps {p : X → List E} {q : X → List J} (r : Ring f x l)
    (e : ∀ y, q (f y) = (p y).reverse.map u)
    (last : ∃ a w, l.map p = a ++ [w]) :
    l.reverse.map q = (backwards (l.map p)).map (List.map u) := by
  obtain ⟨a,w,j⟩ := last
  let g := fun y : List E => y.reverse.map u
  have b : q ∘ f = g ∘ p := funext e
  have h := congrArg (List.map q) r.line.index
  rw [List.map_cons,List.map_map,b,← List.map_map,j,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,← List.cons_append] at h
  have le : (q x::a.map g).length = (l.map q).length := by
    have z := congrArg List.length j
    simp at z ⊢; omega
  obtain ⟨eq,c⟩ := List.append_inj h le
  have m : g w = q x := List.singleton_inj.mp c
  rw [List.map_reverse,← eq,← m,j]
  simp [backwards,g,List.map_map,Function.comp_def]

theorem flag_seam (h : Seam k t) (q : ∀ w, w ∈ k → ∀ e, e ∈ w → v (u e) = t e) :
    Seam ((backwards k).map (List.map u)) v := by
  apply signed_map (backwards_seam h)
  obtain ⟨a,w,rfl,_,_⟩ := h
  intro b m e t
  simp [backwards] at m
  rcases m with ⟨l,r,rfl⟩|rfl
  · exact q l (List.mem_append.mpr (.inl r)) _ (List.mem_reverse.mp t)
  · exact q _ (by simp) _ (List.mem_reverse.mp t)

end Reach.Tape
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

variable {t : Signal E} {v : Signal J}
theorem seam {z : Page R S u b} (h : Recut R S u b z)
    (kept : ∀ e, R.keep e = true → v (u e) = t e)
    (i : Bool) (q : Seam (R.page.intervals i) t) :
    Seam (z.intervals i) v := by
  have bits : ∀ w, w ∈ R.page.intervals i → ∀ e, e ∈ w → v (u e) = t e := by
    rintro _ e f a
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp e
    exact kept _ (member_read a).1
  rw [Survey.intervals,h.band]
  cases b
  · have a : (R.page.band i).map (gap S.keep z.arc) =
        (R.page.intervals i).map (List.map u) := by
      rw [Survey.intervals,List.map_map]
      exact congrArg (fun g => (R.page.band i).map g) (funext (fun x =>
        (m.forward z.compress rfl x).2))
    rw [orderList,ite_eq_right (by decide),a]
    exact signed_map q bits
  · have last : ∃ a w, (R.page.band i).map (gap R.keep R.page.arc) = a ++ [w] := by
      obtain ⟨a,w,e,_⟩ := q
      exact ⟨a,w,e⟩
    have r : ∃ x, Ring R.page.hop x (R.page.band i) := by
      have yes : (R.page.band i) ≠ [] := by
        obtain ⟨a,w,k⟩ := last
        intro n; simp [n] at k
      simp only [Survey.band,rows] at yes ⊢
      split at yes <;> split <;> first | contradiction |
        exact ((R.page.order _).circle.resolve_left yes)
    obtain ⟨x,l⟩ := r
    rw [orderList,ite_eq_left rfl,flip_gaps l (fun y => (m.backward z.compress rfl y).2) last]
    exact flag_seam q bits

end Mirror
end Reach.Tape
