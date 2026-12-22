module
public import Reach.WordParity

@[expose] public section

/-! If a balanced support sees four transitions on a single facial
walk, it contains a nonempty proper balanced support. Two copies of
a bridge on a face are explicitly counted. -/
namespace Reach.Words
open Flux

variable {V E : Type} {W : List (List E)} {w L : List E} {s : Signal E}

structure Map (p : Ends V E) (L : List E) (W : List (List E)) : Prop where
  twice : W.flatten.Perm (L++L)
  closed : ∀ w, w ∈ W → ∃ x, Walk p x x w
  switches : ∀ s, flat W s → ∃ c, ∀ e, e ∈ L → s e = delta p c e

theorem Map.vanish {p : Ends V E} (g : Map p L W) (c : Signal V) :
    flat W (delta p c) := by
  intro w m
  obtain ⟨x,h⟩ := g.closed _ m
  rw [gradient h,Bool.xor_self]

theorem flat_perm {W Z : List (List E)} (h : W.Perm Z) :
    flat W s ↔ flat Z s := by
  simp only [flat,h.mem_iff]

theorem Map.reorder {p : Ends V E} (g : Map p L W) {Z : List (List E)}
    (eq : W.Perm Z) : Map p L Z :=
  ⟨eq.flatten.symm.trans g.twice,fun _ m => g.closed _ (eq.mem_iff.mpr m),
    fun a h => g.switches a ((flat_perm eq).mpr h)⟩

theorem Map.presence {p : Ends V E} (g : Map p L W) (m : w ∈ W) : w ⊆ L := by
  intro e k
  have inside : e ∈ W.flatten := List.mem_flatten.mpr ⟨w,m,k⟩
  exact (List.mem_append.mp (g.twice.mem_iff.mp inside)).elim id id

def active (W : List (List E)) (s : Signal E) :=
  W.filter (fun w => 0 < (w.filter s).length)

theorem demands (h : flat W s) : 2*(active W s).length ≤ (W.flatten.filter s).length := by
  induction W with
  | nil => simp [active]
  | cons w W ih =>
    have k := ih (fun y m => h y (.tail _ m))
    rw [List.flatten_cons,List.filter_append,List.length_append]
    by_cases m : 0 < (w.filter s).length
    · have t := even_two _ (h w (.head _)) m
      rw [show active (w::W) s = w :: active W s from by simp only [active,List.filter_cons,decide_eq_true_iff,m,ite_true],List.length_cons]
      omega
    · rw [show active (w::W) s = active W s from by simp only [active,List.filter_cons,decide_eq_true_iff,m,ite_false]]
      omega

theorem twice_even (h : W.flatten.Perm (L++L)) (s : Signal E) :
    parity W.flatten s = false := by rw [perm h,append,Bool.xor_self]

theorem inactive {t : Signal E} (h : flat (active W s) t)
    (sub : ∀ e, t e = true → s e = true) : flat W t := by
  intro w m
  by_cases k : 0 < (w.filter s).length
  · exact h _ (List.mem_filter.mpr ⟨m,decide_eq_true k⟩)
  · apply off
    intro e r
    have miss : ¬ t e = true := by
      intro yes
      have use : e ∈ w.filter s := List.mem_filter.mpr ⟨r,sub e yes⟩
      have pos := List.length_pos_of_mem use
      exact k pos
    simpa using miss

variable [DecidableEq E]

theorem smaller_cut (nd : L.Nodup) (double : (w::W).flatten.Perm (L++L))
    (balanced : flat (w::W) s) (bad : 4 ≤ (w.filter s).length) :
    ∃ t, flat (w::W) t ∧ carried (L.filter s) t ∧
      (∃ x, x ∈ L.filter s ∧ t x = true) ∧ (∃ y, y ∈ L.filter s ∧ t y = false) := by
  have len := (double.filter s).length_eq
  simp only [List.flatten_cons,List.filter_append,List.length_append] at len
  have demand := demands (s := s) (W := W) (fun _ m => balanced _ (.tail _ m))
  have pos : 0 < (L.filter s).length := by omega
  obtain ⟨y,m⟩ := List.exists_mem_of_length_pos pos
  have few : (active W s).length < ((L.filter s).erase y).length := by
    rw [List.length_erase_of_mem m]
    omega
  have distinct := nd.filter s
  obtain ⟨t,sub,⟨x,nonempty⟩,ok⟩ := dependent (distinct.erase _) few
  have only : carried (L.filter s) t := fun a k => List.mem_of_mem_erase (sub _ k)
  have exclude : ¬t y = true := fun k => List.Nodup.not_mem_erase distinct (sub _ k)
  have solved := inactive ok (fun e q => (List.mem_filter.mp (only e q)).2)
  refine ⟨t,?_,only,⟨x,only x nonempty,nonempty⟩,⟨y,m,by simpa using exclude⟩⟩
  intro z u
  rcases List.mem_cons.mp u with rfl|u
  · have r := twice_even double t
    simpa only [List.flatten_cons,append,joined solved,Bool.xor_false] using r
  · exact solved _ u

theorem four (nd : L.Nodup) (double : W.flatten.Perm (L++L))
    (h : flat W s) (m : w ∈ W) (bad : 4 ≤ (w.filter s).length) :
    ∃ t, flat W t ∧ carried (L.filter s) t ∧
      (∃ x, x ∈ L.filter s ∧ t x = true) ∧ (∃ y, y ∈ L.filter s ∧ t y = false) := by
  have a := List.perm_cons_erase m
  obtain ⟨t,z,r⟩ := smaller_cut nd (a.flatten.symm.trans double) ((flat_perm a).mp h) bad
  exact ⟨t,(flat_perm a).mpr z,r⟩

end Reach.Words
