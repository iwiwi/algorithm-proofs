module
public import Reach.LeafMap

@[expose] public section

/-! Some marks are now pairs of darts of retained edges. In an old
first-return arc, only the initial dart changes. The new arc starts at
the other end of the new strip if present and reads exactly one extra
edge in that case. -/
namespace Reach.Tape
open Flux Words

variable {E X V : Type} {r : Dart E → Dart E} {p : Ends V E} {a : Signal V}
    {old new : Signal E} {u : X → Dart E} {hop m : X → X}
    {arc : X → List (Dart E)} {l : List (Dart E)} {x y : Dart E}

theorem Line.replace {B : Type} {f g : B → B} {x y : B} {t : List B}
    (h : Line f x y t) (eq : ∀ v, v ∈ t → f v = g v) :
    Line g x y t := by
  induction h with
  | stop => exact .stop _
  | @go v y t s ih =>
    apply Line.go
    rw [← eq _ (.head _)]
    exact ih (fun w b => eq _ (.tail _ b))

theorem read_eq (h : ∀ v, v ∈ l → old v.1 = new v.1) :
    read old l = read new l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have e := ih (fun v m => h _ (.tail _ m))
    have b := h x (.head _)
    cases bit : new x.1 <;> simp [read,b,bit] at e ⊢ <;> exact e

theorem read_perm {t : List (Dart E)} (q : l.Perm t) (k : Signal E) :
    (read k l).Perm (read k t) :=
  (q.filter _).map _

structure Surgery (p : Ends V E) (r : Dart E → Dart E) (a : Signal V)
    (old new : Signal E) (u : X → Dart E) (hop : X → X)
    (arc : X → List (Dart E)) (m : X → X) : Prop where
  entries : Gates p a old u
  before : Compression (spin r old) u hop arc
  keep : ∀ e, old e = true → new e = true
  inside : ∀ x t, t ∈ arc x → a (site p t) = true
  mate : ∀ x, u (m x) = move new (u x)

def pass (u : X → Dart E) (m : X → X) (arc : X → List (Dart E)) (x : X) :=
  u (m x) :: (arc x).tail

namespace Surgery
variable (h : Surgery p r a old new u hop arc m)

include h

theorem back (x : X) : m (m x) = x :=
  h.entries.inj (by rw [h.mate,h.mate,move_move])

theorem same {x : X} (off : new (u x).1 = false) : m x = x :=
  h.entries.inj (by rw [h.mate,move,ite_eq_right (by simp [off])])

theorem long {x : X} (on : new (u x).1 = true) : u (m x) = twin (u x) := by
  rw [h.mate,move,ite_eq_left on]

theorem image (t : Dart E) : imageOf (u ∘ m) t ↔ imageOf u t := by
  constructor
  · exact fun ⟨x,z⟩ => ⟨m x,z⟩
  · rintro ⟨x,rfl⟩
    exact ⟨m x,by simp [h.back]⟩

theorem tail_kept (x : X) (t : Dart E) (s : t ∈ (arc x).tail) :
    old t.1 = true ∧ new t.1 = true := by
  obtain ⟨v,e,f⟩ := h.before.leg x
  rw [e,List.tail_cons] at s
  have inside := h.inside x t (e.symm ▸ List.mem_cons_of_mem _ s)
  have b : old t.1 = true := by
    cases t₁ : old t.1
    · exact False.elim (f.openRun t s ((h.entries.labels _).mpr ⟨inside,t₁⟩))
    · rfl
  exact ⟨b,h.keep _ b⟩

theorem step (x : X) : spin r new (u (m x)) = spin r old (u x) := by
  rw [spin,h.mate,move_move,spin,move,ite_eq_right (by simp [(h.entries.inside x).2])]

theorem after : Compression (spin r new) (u ∘ m) (m ∘ hop) (pass u m arc) := by
  constructor
  · intro x y e
    exact (h.back x).symm.trans ((congrArg m (h.entries.inj e)).trans (h.back y))
  intro x
  obtain ⟨t,e,pick⟩ := h.before.leg x
  refine ⟨t,by simp [pass,e],?_⟩
  simp only [Function.comp_apply,h.step,h.back]
  refine ⟨pick.walk.replace ?_,(h.image _).mpr pick.hit,?_⟩
  · intro v b
    have y := h.tail_kept x v (by simpa [e] using b)
    simp [spin,move,y.1,y.2]
  · intro v b g
    exact pick.openRun v b ((h.image _).mp g)

theorem read_pass (x : X) : read new (pass u m arc x) =
    if new (u x).1 then (u x).1 :: read old (arc x) else read old (arc x) := by
  have t : read new (arc x).tail = read old (arc x).tail := by
    apply read_eq
    intro v b
    have z := h.tail_kept _ _ b
    exact z.2.trans z.1.symm
  have same : (u (m x)).1 = (u x).1 := by rw [h.mate]; unfold move; split <;> rfl
  obtain ⟨v,e,_⟩ := h.before.leg x
  rw [e,List.tail_cons] at t
  have off := (h.entries.inside x).2
  cases bit : new (u x).1 <;> simp [pass,e,read,same,bit,off] at t ⊢ <;> exact t

theorem route_face {F : Type} {d : Ends F E} {L : List E} {i : F → F}
    (o : Orders p d r) (cl : Collapse d L new i) (all : ∀ e, e ∈ L) (x : X) :
    anchor (relabel d i) (u ∘ m) (m (hop x)) =
      anchor (relabel d i) (u ∘ m) x :=
  (face_path o cl all (h.after.leg x).walk.endPath).symm

end Surgery
end Reach.Tape
