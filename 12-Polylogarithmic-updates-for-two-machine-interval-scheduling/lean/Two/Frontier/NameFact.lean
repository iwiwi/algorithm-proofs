module
public import Two.Frontier.HandleFacts

@[expose] public section

namespace Two

open Keys Machine

/-- The tape and the public list agree up to a permutation of occurrences. -/
structure Represents (P : Int) (t : Tape) (s : List Job) : Prop where
  hp : 0 < P
  live : Active P s
  valid : t.Within P
  perm : (t.jobs P).Perm s

def fromJobs (P : Int) : List Job → Tape
  | [] => Tape.blank
  | j::l => (fromJobs P l).change (command P j true)

variable {P : Int} {s : List Job} {t : Tape} {u : Request} {a j : Job}

theorem tag_id (v : Sound P j) (w : Sound P a) (e : tag P j = tag P a) : j.id = a.id := by
  have := (tag_decode v.1).2
  have := (tag_decode w.1).2
  rw [e] at *
  omega

theorem decode_insert (t : Tape) (v : Sound P j) :
    (t.change (command P j true)).wave P (tag P j) = j := by
  have z : (t.change (command P j true)).start (tag P j) = j.l :=
    (t.change_key (command P j true)).2
  rw [Tape.wave,z,(tag_decode v.1).1,(tag_decode v.1).2]; simp

theorem Tape.Within.membership {e : Edit} (hp : 0 < P) (v : t.Within P)
    (w : e.Within P) (h : tag P a ≠ e.key) :
    a ∈ (t.change e).jobs P ↔ a ∈ t.jobs P := by
  rw [mem_jobs,mem_jobs]
  constructor
  · rintro ⟨z,m,rfl⟩
    rw [wave_tag hp _ ((v.change w).inside _ m).1] at h
    refine ⟨z,(change_off t e h).1.mp m,?_⟩
    simp [wave,(change_off t e h).2]
  · rintro ⟨z,m,rfl⟩
    rw [wave_tag hp _ (v.inside _ m).1] at h
    refine ⟨z,(change_off t e h).1.mpr m,?_⟩
    simp [wave,(change_off t e h).2]

namespace Represents

variable (v : Represents P t s)
include v

theorem size : t.size = s.length := (Tape.jobs_length ..).symm.trans v.perm.length_eq

theorem report : Maximum s (t.report P) := (v.valid.optimal v.hp).perm v.perm

theorem key_in (h : a ∈ s) : tag P a ∈ t.dom := by
  obtain ⟨z,m,rfl⟩ := (Tape.mem_jobs ..).mp (v.perm.mem_iff.mpr h)
  rwa [Tape.wave_tag v.hp _ (v.valid.inside _ m).1]

theorem advance (h : Allowed P s u) : Represents P (t.change (u.edit P s)) (u.apply s) := by
  have act := v.live.advance h
  have good : (u.edit P s).Within P := command_ok (v.live.sound h) _
  have valid := v.valid.change good
  refine ⟨v.hp,act,valid,?_⟩
  apply (List.perm_ext_iff_of_nodup (valid.nodup v.hp) act.nodup).mpr
  intro a
  have stable := fun e => (v.valid.membership v.hp good (a:=a) e).trans v.perm.mem_iff
  cases u with
  | insert j =>
    change a ∈ (t.change (command P j true)).jobs P ↔ a ∈ j::s
    have g : Sound P j := h.2
    by_cases e : tag P a = tag P j
    · have m : tag P j ∈ (t.change (command P j true)).dom :=
        (t.change_key _).1.mpr rfl
      constructor
      · intro k
        obtain ⟨z,d,rfl⟩ := (Tape.mem_jobs ..).mp k
        rw [Tape.wave_tag v.hp _ (valid.inside _ d).1] at e
        rw [e,decode_insert t g]
        exact .head _
      · intro k
        rcases List.mem_cons.mp k with rfl|n
        · exact (Tape.mem_jobs ..).mpr ⟨_,m,decode_insert t g⟩
        · have x := tag_id (v.live.2 _ n) g e
          exact False.elim (h.1 (List.mem_map.mpr ⟨a,n,x⟩))
    · have k : a ≠ j := fun z => e (z ▸ rfl)
      exact (stable e).trans (by simp [k])
  | erase i =>
    let j := findJob i s
    have mj : j ∈ s := (v.live.found h).1
    have id : j.id = i := (v.live.found h).2.1
    change a ∈ (t.change (command P j false)).jobs P ↔
      a ∈ s.filter (fun x => decide (x.id ≠ i))
    rw [List.mem_filter,decide_eq_true_eq]
    by_cases e : tag P a = tag P j
    · constructor
      · intro m
        obtain ⟨z,b,rfl⟩ := (Tape.mem_jobs ..).mp m
        rw [Tape.wave_tag v.hp _ (valid.inside _ b).1] at e
        rw [e] at b
        have : false = true := (t.change_key (command P j false)).1.mp b
        contradiction
      · rintro ⟨m,y⟩
        exact (y ((tag_id (v.live.2 _ m) (v.live.2 _ mj) e).trans id)).elim
    · apply (stable e).trans
      symm
      apply and_iff_left_of_imp
      intro m y
      exact e (congrArg (tag P) (v.live.unique m mj (y.trans id.symm)))

end Represents

theorem fromJobs_correct (hp : 0 < P) (v : Active P s) : Represents P (fromJobs P s) s := by
  induction s with
  | nil => exact ⟨hp,v,Tape.Within.blank P,List.Perm.nil⟩
  | cons j l ih =>
    have d := List.nodup_cons.mp v.1
    exact (ih ⟨d.2,fun _ m => v.2 _ (.tail _ m)⟩).advance
      (u:=.insert j) ⟨d.1,v.2 _ (.head _)⟩

end Two
