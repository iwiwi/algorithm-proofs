module
public import Reach.Aiming

@[expose] public section

/-! If two boundary positions of a connected retained graph are in
the same collapsed face, the local successor walks between them. A
second orbit would give a nonzero integral of a gradient. -/
namespace Reach.Tape
open Flux Words
variable {E V F J : Type} {r : Dart E → Dart E} {k : Signal E}
    {p : Ends V E} {d : Ends F E} {i : F → J} {L : List E}
    {x y : Dart E} {w : List (Dart E)}

def track (r : Dart E → Dart E) (k : Signal E) : Rel (Dart E) :=
  fun x y => spin r k x = y ∨ k x.1 = true ∧ twin x = y

theorem travel_spoke (r : Dart E → Dart E) (k : Signal E) (x : Dart E) :
    Path (track r k) x (r x) := by
  cases bit : k x.1
  · exact .edge (.inl (by simp [spin,move,bit]))
  · exact (Path.edge (E := track r k) (.inr ⟨bit,rfl⟩)).step
      (.inl (by simp [spin,move,bit,twin_inc,twin_twin]))

theorem via_spoke (o : Orders p d r) (k : Signal E) (same : site p x = site p y) :
    Path (track r k) x y := by
  apply (o.runs _ _ same).expand
  intro a b eq
  exact eq ▸ travel_spoke r k a

theorem travel_tree (o : Orders p d r)
    (path : Path (whole p (L.filter k)) (site p x) (site p y)) :
    Path (track r k) x y := by
  suffices ∀ a, Path (whole p (L.filter k)) (site p x) a →
      ∀ b, site p b = a → Path (track r k) x b from this _ path y rfl
  intro a h
  induction h with
  | nil => exact fun _ eq => via_spoke o k eq.symm
  | @step a b _ t ih =>
    intro q e
    obtain ⟨s,m,j⟩ := t
    obtain ⟨u,rfl,l,g⟩ := as_slot j
    exact ((ih u l).step (.inr ⟨(List.mem_filter.mp m).2,rfl⟩)).trans
      (via_spoke o k (g.trans e.symm))

variable [DecidableEq E]

def present (w : List (Dart E)) : Signal (Dart E) := fun x => decide (x ∈ w)

theorem ring_constant (o : Orders p d r) (a : Ring (spin r k) x w) (y : Dart E) :
    present w (spin r k y) = present w y := by
  have back (h : spin r k y ∈ w) : y ∈ w := by
    have m := a.read.symm.subset h
    obtain ⟨t,z,e⟩ := List.mem_map.mp m
    exact (spin_inj o k e) ▸ z
  exact decide_eq_decide.mpr ⟨back,fun m => a.closed m⟩

theorem parity_one (e : E) (l : List E) :
    parity l (unit e) = (decide (l.count e % 2 = 1)) := by
  induction l with
  | nil => simp [parity]
  | cons a l ih =>
    by_cases m : a = e
    · subst a
      rcases (show l.count e % 2 = 0 ∨ l.count e % 2 = 1 by omega) with h|h <;>
        simp [parity,ih,unit,h,Nat.add_mod]
    · simp [parity,ih,unit,m]

theorem read_edge (u : w.Nodup) (on : k y.1 = true) :
    parity (read k w) (unit y.1) = (present w y ^^ present w (twin y)) := by
  rw [parity_one,count_read,ite_eq_left on,u.count,u.count]
  obtain ⟨e,b⟩ := y
  cases b <;> by_cases s : (e,false) ∈ w <;> by_cases t : (e,true) ∈ w <;>
    simp [present,twin,s,t]

variable [DecidableEq J]

theorem integrate (o : Orders p d r) (cl : Collapse d L k i) (l : ∀ e, e ∈ L)
    (nd : L.Nodup) (a : Ring (spin r k) x w)
    (walk : Path (track r k) x y) :
    ∃ s, balance (relabel d i) (L.filter k) s =
      plus (unit (site (relabel d i) x)) (unit (site (relabel d i) y)) ∧
      parity (read k w) s = (present w x ^^ present w y) := by
  induction walk with
  | nil =>
    refine ⟨zero,?_,by simp [empty]⟩
    rw [plus_self]
    exact no_flow _ _ _ (fun _ _ => rfl)
  | @step b c _ e ih =>
    obtain ⟨s,h,m⟩ := ih
    rcases e with rfl|⟨on,rfl⟩
    · exact ⟨s,by rw [face_stays o cl l,h],by rw [ring_constant o a,m]⟩
    refine ⟨plus s (unit b.1),?_,?_⟩
    · rw [Flux.sum,h,pulse _ (nd.sublist List.filter_sublist) (List.mem_filter.mpr ⟨l _,on⟩),
        column_pair (ends _ b),combine]
    · rw [linear,m,read_edge a.once on]
      simp

variable [DecidableEq V]

theorem around_face (o : Orders p d r) (cl : Collapse d L k i) (l : ∀ e, e ∈ L)
    (nd : L.Nodup) (pl : Plane p (relabel d i) (L.filter k))
    (path : Path (whole p (L.filter k)) (site p x) (site p y))
    (same : site (relabel d i) x = site (relabel d i) y) :
    Path (Step (spin r k)) x y := by
  obtain ⟨w,rw₁⟩ := exists_ring _ (spin_inj o k) _ (all_slots l) x
  obtain ⟨s,b,t⟩ := integrate o cl l nd rw₁ (travel_tree o path)
  rw [same,plus_self] at b
  obtain ⟨c,h⟩ := pl.zero b
  have eq : parity (read k w) s = parity (read k w) (delta p c) :=
    equal (fun e m => h _ (List.mem_filter.mpr ⟨l _,(member_read m).1⟩))
  rw [eq,gradient (walking o rw₁.line),Bool.xor_self] at t
  apply rw₁.mem.mp
  simpa [present,rw₁.start] using t

end Reach.Tape
