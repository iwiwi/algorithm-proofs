module
public import Two.Frontier.Transfer

@[expose] public section
namespace Two.Label.Shelf

def modify (P : Int) (b : Bool) (l : List Job) (t : Tape) :=
  (actions P b l).foldl Tape.change t

variable {s : Shelf} {P : Int} {u : Request} {j a : Job} {t : Tape} {l c : List Job}

theorem erase_one (p : 0<P) (v : t.Within P) (h : Active P c)
    (q : t.jobs P ⊆ c) (m : j∈c) (a : Job) :
    a ∈ (t.change (command P j false)).jobs P ↔ a∈t.jobs P ∧ a≠j := by
  have z := command_ok (h.2 _ m) false
  by_cases e : tag P a=tag P j
  · constructor
    · intro w
      obtain ⟨x,k,rfl⟩ := (Tape.mem_jobs ..).mp w
      rw [Tape.wave_tag p _ ((v.change z).inside _ k).1] at e
      rw [e] at k
      have : false=true := (t.change_key (command P j false)).1.mp k
      contradiction
    · rintro ⟨w,f⟩
      exact False.elim (f (h.unique (q w) m (tag_id (h.2 _ (q w)) (h.2 _ m) e)))
  · exact (v.membership p z e).trans (and_iff_left (fun (r : a=j) => e (r ▸ rfl))).symm

theorem add_one (p : 0<P) (v : t.Within P) (h : Active P c)
    (q : t.jobs P ⊆ c) (m : j∈c) (a : Job) :
    a ∈ (t.change (command P j true)).jobs P ↔ a=j ∨ a∈t.jobs P := by
  have z := command_ok (h.2 _ m) true
  by_cases e : tag P a=tag P j
  · have k : j ∈ (t.change (command P j true)).jobs P :=
      (Tape.mem_jobs ..).mpr ⟨_,(t.change_key _).1.mpr rfl,decode_insert t (h.2 _ m)⟩
    constructor
    · intro w
      obtain ⟨x,r,rfl⟩ := (Tape.mem_jobs ..).mp w
      rw [Tape.wave_tag p _ ((v.change z).inside _ r).1] at e
      rw [e,decode_insert t (h.2 _ m)]
      exact .inl rfl
    · rintro (rfl|w)
      · exact k
      · rwa [h.unique (q w) m (tag_id (h.2 _ (q w)) (h.2 _ m) e)]
  · exact (v.membership p z e).trans (or_iff_right (fun (r : a=j) => e (r ▸ rfl))).symm

theorem erase_all (p : 0<P) (v : t.Within P) (h : Active P c)
    (q : t.jobs P ⊆ c) (m : l ⊆ c) :
    (modify P false l t).Within P ∧
    ∀ a, a ∈ (modify P false l t).jobs P ↔ a∈t.jobs P ∧ a∉l := by
  induction l generalizing t with
  | nil => exact ⟨v,fun _ => (and_iff_left (show _ ∉ ([]:List Job) from List.not_mem_nil)).symm⟩
  | cons j l ih =>
    have u := m (.head _)
    have f := erase_one p v h q u
    have k := ih (v.change (command_ok (h.2 _ u) false))
      (fun _ y => q ((f _).mp y).1) (fun _ y => m (.tail _ y))
    refine ⟨k.1,fun a => (k.2 a).trans ?_⟩
    rw [f,List.mem_cons]; grind

theorem add_all (p : 0<P) (v : t.Within P) (h : Active P c)
    (q : t.jobs P ⊆ c) (m : l ⊆ c) :
    (modify P true l t).Within P ∧
    ∀ a, a ∈ (modify P true l t).jobs P ↔ a∈l ∨ a∈t.jobs P := by
  induction l generalizing t with
  | nil => exact ⟨v,fun _ => (or_iff_right (show _ ∉ ([]:List Job) from List.not_mem_nil)).symm⟩
  | cons j l ih =>
    have u := m (.head _)
    have f := add_one p v h q u
    have k := ih (v.change (command_ok (h.2 _ u) true))
      (fun _ y => ((f _).mp y).elim (fun r => r.symm ▸ u) (fun a => q a))
      (fun _ y => m (.tail _ y))
    refine ⟨k.1,fun a => (k.2 a).trans ?_⟩
    rw [f,List.mem_cons]; grind

theorem sweep_tape (g : Grove) (d : Dimensions) (l : List Edit) :
    (g.sweep d l).tape=l.foldl Tape.change g.tape := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih => exact ih (g.edit d e)

theorem Update.tape {g : Grove} {d : Dimensions} (v : Update d.P s u)
    (old : Represents d.P g.tape s.labels) :
    Represents d.P (g.sweep d (s.script d.P u)).tape (s.after u).labels := by
  rw [sweep_tape,script,List.foldl_append]
  have r := erase_all old.hp old.valid old.live old.perm.subset v.gone
  have a := v.correct.1.active
  have b : (modify d.P false (s.outgoing u) g.tape).jobs d.P ⊆ (s.after u).labels := by
    intro x m
    obtain ⟨h,k⟩ := (r.2 x).mp m
    exact (v.covers x).mpr (.inr ⟨old.perm.mem_iff.mp h,k⟩)
  have y := add_all old.hp r.1 a b v.added
  refine ⟨old.hp,a,y.1,(List.perm_ext_iff_of_nodup (y.1.nodup old.hp) a.nodup).mpr ?_⟩
  intro j
  exact (y.2 j).trans (by rw [r.2 j,old.perm.mem_iff,v.covers])

end Two.Label.Shelf
