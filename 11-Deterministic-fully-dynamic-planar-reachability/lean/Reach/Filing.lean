module
public import Reach.Inheritance

@[expose] public section

/-! Finite directories of bands, circles and marked darts. Each
circle is filed under its child and its collapsed face name. -/
namespace Reach.Tape
open Flux Words Ribbons
variable {X Y : Type}

theorem terminal {l : List X} (m : l ≠ []) : ∃ w x, l = w ++ [x] := by
  cases e : l.reverse with
  | nil => simp at e; contradiction
  | cons x w =>
    exact ⟨w.reverse,x,by simpa using congrArg List.reverse e⟩

def Directory (X : Type) := ∃ l : List X, l.Nodup ∧ ∀ x, x ∈ l

theorem without_repeats (l : List X) :
    ∃ k : List X, k.Nodup ∧ ∀ x, x ∈ l → x ∈ k := by
  classical
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨k,t,h⟩ := ih
    by_cases m : x ∈ k
    · exact ⟨k,t,fun a b => (List.mem_cons.mp b).elim (fun e => e.symm ▸ m) (h a)⟩
    exact ⟨x::k,List.nodup_cons.mpr ⟨m,t⟩,fun a b =>
      List.mem_cons.mpr ((List.mem_cons.mp b).imp_right (h a))⟩

theorem directory {j : X → Y} {l : List Y} (inj : Inject j) (all : ∀ x, j x ∈ l) : Directory X := by
  classical
  let pick := fun y => if h : ∃ x, j x = y then some (Classical.choose h) else none
  obtain ⟨k,a,b⟩ := without_repeats (l.filterMap pick)
  refine ⟨k,a,fun x => b x (List.mem_filterMap.mpr ⟨_,all x,?_⟩)⟩
  have yes : ∃ z, j z = j x := ⟨x,rfl⟩
  simp only [pick,dite_eq_left yes]
  exact congrArg some (inj (Classical.choose_spec yes))

theorem Directory.sum (a : Directory X) (b : Directory Y) : Directory (Sum X Y) := by
  obtain ⟨l,_,m⟩ := a
  obtain ⟨k,_,n⟩ := b
  obtain ⟨w,h,j⟩ := without_repeats (l.map Sum.inl ++ k.map Sum.inr)
  refine ⟨w,h,fun x => j x ?_⟩
  cases x with
  | inl a => exact List.mem_append.mpr (.inl (List.mem_map_of_mem (m a)))
  | inr a => exact List.mem_append.mpr (.inr (List.mem_map_of_mem (n a)))

theorem Directory.list (a : Directory X) (x : X) : ∃ l : List X, Universe l := by
  obtain ⟨l,t,h⟩ := a
  exact ⟨l,t,h,x,h x⟩

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}

abbrev Window (C : Bool → Panel p d r L) :=
  Sigma fun b => { j : F // imageOf (C b).tag j }

abbrev Strip (R : Panel p d r L) (C : Bool → Panel p d r L) :=
  {e : E // betweenEdges R C e}

def window (C : Bool → Panel p d r L) (x : DoublePins C) : Window C :=
  ⟨x.1,(C x.1).tag x.2,x.2,rfl⟩

def Closing (C : Bool → Panel p d r L) (last : Window C → DoublePins C) :=
  ∀ (i : Bool) (j : {f : F // imageOf (C i).tag f}), ∃ l : List (C i).X, ∃ x,
    (C i).page.seq j.val = l ++ [x] ∧ last ⟨i,j⟩ = ⟨i,x⟩

theorem closing (C : Bool → Panel p d r L) :
    ∃ last, Closing C last := by
  have pick (i : Bool) (j : {f : F // imageOf (C i).tag f}) :
      ∃ l x, (C i).page.seq j.val = l ++ [x] := by
    apply terminal
    obtain ⟨v,h⟩ := j.property
    have m := ((C i).page.order j.val).full v |>.mpr h
    exact fun e => by rw [e] at m; contradiction
  have second i j := Classical.choose_spec (pick i j)
  exact ⟨fun h => ⟨h.1,Classical.choose (second h.1 h.2)⟩,
    fun i j => ⟨_,_,Classical.choose_spec (second i j),rfl⟩⟩

variable {last : Window C → DoublePins C}

theorem Closing.back (h : Closing C last) (q : Window C) : window C (last q) = q := by
  obtain ⟨i,j⟩ := q
  obtain ⟨l,x,t,e⟩ := h i j
  have mem : x ∈ (C i).page.seq j.val := by simp [t]
  have ok : (C i).tag x = j.val := (((C i).page.order _).full _).mp mem
  rw [e]
  exact congrArg (Sigma.mk i) (Subtype.ext ok)

theorem same_window (i : Bool) (x y : (C i).X) :
    window C ⟨i,x⟩ = window C ⟨i,y⟩ ↔ (C i).tag x = (C i).tag y := by
  simp [window,Sigma.mk.injEq,Subtype.ext_iff]

theorem walk_circle (x y : DoublePins C) (e : window C x = window C y) :
    Path (Step (hopBoth C)) x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  have eq : i = j := congrArg Sigma.fst e
  subst j
  have a := (same_window i x y).mp e
  have t := ((C i).page.order _).between (A := x) (B := y) a rfl
  clear a e
  induction t with
  | nil => exact .nil
  | step _ h ih => exact ih.step (congrArg (Sigma.mk i) h)

theorem Union.register (z : Union R C) (cut : Closing C last) :
    ∃ l : List (Sum (Strip R C) (Window C)), Universe l := by
  obtain ⟨e,b⟩ := z.connected
  have a : Directory (Strip R C) :=
    directory (j := Subtype.val) Subtype.ext (fun _ => R.page.region.labels _)
  have u : Inject (mergedPins C ∘ last) := by
    intro x y h
    have m : last x = last y := z.joint.inj h
    exact (cut.back _).symm.trans ((congrArg (window C) m).trans (cut.back _))
  have w := directory u (fun _ => all_slots R.page.region.labels _)
  exact (a.sum w).list (.inl ⟨e,b⟩)

end Reach.Tape
