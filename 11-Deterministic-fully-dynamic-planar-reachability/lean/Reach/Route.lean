module
public import Reach.Fundamental

@[expose] public section

/-! Route every surviving edge on precisely the tree cuts that separate
its ends. No connectivity assumption on the surviving primal is needed. -/
namespace Reach.Decrement
open Flux

variable {P V E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r : V} {level : V → Nat} {R : Nat} {s : State V E} {U : List P} {W : List V}

theorem dual_constant (h : Valid d L F r level R s)
    (c : Signal V) (ok : Free.null d (blocked s) c) : ∀ x, c r = c x := by
  have q := h.upper.tree
  have same := h.free.fibers c (fun a m => ok _ (.inl m))
  have usingTag (x y : V) (e : s.A x y) : c x = c y := by
    have eq (z) : (c ∘ s.f) z = c z :=
      same _ _ (q.fix _ (q.active z))
    have edge := Tag.through (h.names _ _ e).2 c
    have funcs : c ∘ s.f = c := funext eq
    rw [funcs,ok _ (.inr ⟨_,_,e,rfl⟩)] at edge
    simpa using edge.symm
  have fromRoot (x) (a : Path s.A r x) : c r = c x := by
    induction a with
    | nil => rfl
    | step _ e ih => exact ih.trans (usingTag _ _ e)
  intro x
  exact (fromRoot _ (q.arbo.spans _ (q.active x))).trans (same _ _ (q.fix _ (q.active x)))

def Acyclic (p : Ends P E) (T : PredV E) :=
  ∀ e, T e → ¬Path (links p (Free.remove T e)) (p e).1 (p e).2

noncomputable def side (p : Ends P E) (T : PredV E) (t : E) :=
  open Classical in fun x => decide (Path (links p (Free.remove T t)) (p t).1 x)

theorem first (p : Ends P E) (T : PredV E) (t : E) : side p T t (p t).1 = true := by
  classical
  exact decide_eq_true (show Path (links p (Free.remove T t)) _ _ from .nil)

theorem last {T : PredV E} (a : Acyclic p T) {t : E} (m : T t) :
    side p T t (p t).2 = false := by
  classical
  exact decide_eq_false (a _ m)

theorem except (p : Ends P E) (T : PredV E) (t : E) (e : E) (m : T e) (ne : e ≠ t) :
    delta p (side p T t) e = false := by
  classical
  have l : links p (Free.remove T t) (p e).1 (p e).2 := ⟨e,⟨m,ne⟩,.inl rfl⟩
  have r : links p (Free.remove T t) (p e).2 (p e).1 := ⟨e,⟨m,ne⟩,.inr rfl⟩
  have eq : side p T t (p e).1 = side p T t (p e).2 :=
    decide_eq_decide.mpr ⟨fun u => u.step l,fun u => u.step r⟩
  rw [delta,eq,Bool.xor_self]

def load (p : Ends P E) (L : List E) (s : State V E) (t : E) :=
  hits p L s (side p (tree L s) t)

variable [DecidableEq V] [DecidableEq P]

theorem budget (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (t : E) (m : tree L s t) : Budget (load p L s t) (1+F.length+2*R) := by
  apply width h map m
  intro a k on
  by_cases e : a = t
  · exact e
  · rw [except p _ _ _ k e] at on
    contradiction

variable [DecidableEq E]

theorem forest (h : Valid d L F r level R s) (map : Sphere p d L U W) :
    Acyclic p (tree L s) := by
  intro e m path
  obtain ⟨a,eq,uses⟩ := along p map.labels (fun _ k => k.1.1) path
  have clean : balance p L (plus a (unit e)) = zero := by
    rw [sum,eq,pulse _ map.labels m.1,column,plus_self]
  obtain ⟨c,k⟩ := map.dual.plane.zero clean
  have null : Free.null d (blocked s) c := by
    intro b z
    have label : b ∈ L := by
      rcases z with (x|f)|⟨x,y,t,rfl⟩
      · exact h.free.dead _ x
      · exact (h.free.horiz _ f).1
      · exact (h.names _ _ t).1
    have off : a b = false := by
      have no : ¬ a b = true := fun bit => (uses _ bit).1.2 z
      simpa using no
    have ne : b ≠ e := fun eq => m.2 (eq ▸ z)
    rw [← k _ label]
    simp [plus,unit,off,ne]
  have same := dual_constant h c null
  have no : ¬a e = true := fun bit => (uses _ bit).2 rfl
  have bad := k e m.1
  simp [delta,plus,unit,no,← same] at bad

omit [DecidableEq V] [DecidableEq E] in
theorem reach_flow {x y : P} {a : Signal E} {T : PredV E} (all : Universe U)
    (eq : balance p L a = plus (unit x) (unit y))
    (paid : ∀ e, a e = true → T e) : Path (links p T) x y := by
  classical
  let c := fun v => decide (Path (links p T) x v)
  have clear : inner L a (delta p c) = false := by
    apply orthogonal
    intro e _ bit
    have l : links p T (p e).1 (p e).2 := ⟨e,paid _ bit,.inl rfl⟩
    have r : links p T (p e).2 (p e).1 := ⟨e,paid _ bit,.inr rfl⟩
    have v : c (p e).1 = c (p e).2 :=
      decide_eq_decide.mpr ⟨fun u => u.step l,fun u => u.step r⟩
    rw [delta,v,Bool.xor_self]
  rw [← incidence all,eq,distribution,unit_inner all,unit_inner all] at clear
  have t : c x = true := decide_eq_true Path.nil
  rw [t] at clear
  exact of_decide_eq_true (show c y = true by simpa using clear)

theorem route (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (e : E) (m : surviving L s e) :
    Path (Boundary.travel p (fun t => tree L s t ∧ load p L s t e)) (p e).1 (p e).2 := by
  obtain ⟨a,eq,uses⟩ := along p map.labels (fun _ k => k.1) (spanning h map e m)
  apply reach_flow map.vertices eq
  intro t paid
  have keep := uses t paid
  let c := side p (tree L s) t
  have charge : delta p c t = true := by
    unfold c
    rw [delta,first,last (forest h map) keep]
    rfl
  have one : inner L a (delta p c) = true := by
    apply single_charge map.labels keep.1 paid charge
    intro u _ ok hot
    by_cases same : u = t
    · exact same
    · change delta p (side p (tree L s) t) u = true at hot
      rw [except _ _ _ _ (uses u ok) same] at hot
      contradiction
  rw [← incidence map.vertices,eq,distribution,unit_inner map.vertices,unit_inner map.vertices] at one
  exact ⟨keep,m,one⟩

end Reach.Decrement
