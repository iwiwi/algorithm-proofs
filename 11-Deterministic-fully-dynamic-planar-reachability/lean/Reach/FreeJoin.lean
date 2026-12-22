module
public import Reach.Free

@[expose] public section

/-! A deletion joining two upper fibers, and color witnesses for
individual arcs of the contracted tree. -/
namespace Reach.Free
open Flux
variable {V E : Type} [DecidableEq V] {d : Ends V E} {L F : List E}
    {X B : PredV E} {f : V → V} {e : E} {s t : V}

theorem joined (state : Good d L F X B f) (m : e ∈ L) (pair : joins d e s t)
    (neq : f s ≠ f t) :
    Good d L F (insert X e) B (Portal.newRep f s t) := by
  have away : ¬inside d f e := by
    unfold inside
    rcases pair with k|k <;> rw [k]
    · exact neq
    · exact Ne.symm neq
  have lift (a) (h : unite X B a) :
      inside d (Portal.newRep f s t) a :=
    congrArg (Arbo.rep (f s) (f t)) (state.same _ h)
  constructor
  · rintro a (old|rfl)
    · exact state.dead a old
    · exact m
  · intro a h
    obtain ⟨k,p,v⟩ := state.horiz a h
    exact ⟨k,p,fun z => z.elim v (fun eq => away (state.same _ (.inr (eq ▸ h))))⟩
  · rintro a ((old|eq)|old)
    · exact lift _ (.inl old)
    · subst a
      unfold inside
      rcases pair with k|k <;> rw [k]
      · exact Portal.rep_equal _ _ _
      · exact (Portal.rep_equal _ _ _).symm
    · exact lift _ (.inr old)
  · intro c flat a b eq
    have old := state.fibers c (fun _ h => flat _ (h.imp_left Or.inl))
    have k := flat e (.inl (.inr rfl))
    rw [delta_pair pair] at k
    have bridge : c s = c t := by simpa using k
    unfold Portal.newRep Arbo.rep at eq
    split at eq <;> split at eq
    · rename_i i j
      exact old _ _ (i.trans j.symm)
    · rename_i i _
      exact (old _ _ i).trans (bridge.symm.trans (old _ _ eq))
    · rename_i _ j
      exact (old _ _ eq).trans (bridge.trans (old _ _ j.symm))
    · exact old _ _ eq
  · intro a h
    obtain ⟨c,u⟩ := state.bridges a h
    by_cases off : delta d c e = false
    · exact ⟨c,u.one,fun _ y => y.elim (u.dead _) (fun eq => eq.symm ▸ off),u.rest⟩
    · let z := fun v => decide (f v = f s)
      have k : respects f z := fun _ _ y => by simp only [z,y]
      have all (b) (m : unite X B b) := monochrome (state.same _ m) k
      have one : delta d z e = true := by rw [delta_pair pair]; simp [z,Ne.symm neq]
      have val : delta d c e = true := by simpa using off
      refine ⟨plus c z,?_,?_,?_⟩
      · rw [delta_plus,plus,u.one,all _ (.inr h)]; rfl
      · rintro b (old|eq)
        · rw [delta_plus,plus,u.dead _ old,all _ (.inl old)]; rfl
        · rw [eq,delta_plus,plus,val,one]; rfl
      · intro b v ne
        rw [delta_plus,plus,u.rest b v ne,all _ (.inr v)]; rfl

end Reach.Free

namespace Reach.Arbo
open Flux
variable {V : Type} {A : Rel V} {r : V} {on : PredV V} {rank : V → Nat}

inductive Label (A : Rel V) (r : V) (mark : Signal V) : V → Bool → Prop where
  | root : Label A r mark r false
  | cross {x y c} : Label A r mark x c → A x y → Label A r mark y (c ^^ mark y)

theorem label_unique {mark : Signal V} (h : Tree A r on rank)
    {x : V} {a b : Bool} (p : Label A r mark x a) (q : Label A r mark x b) : a = b := by
  have no (u) (e : A u r) : False := by
    have := h.strict _ _ e
    rw [h.zero] at this
    omega
  induction p generalizing b with
  | root =>
    cases q with
    | root => rfl
    | cross _ e => exact False.elim (no _ e)
  | @cross x y c l e ih =>
    cases q with
    | root => exact False.elim (no _ e)
    | @cross t _ a k j =>
      have eq := h.unique _ _ _ e j
      subst t
      rw [ih k]

theorem paint (h : Tree A r on rank) (m : Signal V) :
    ∃ c : Signal V, ∀ u v, A u v → (c u ^^ c v) = m v := by
  classical
  let c (x) := decide (Label A r m x true)
  have has (x) (p : Path A r x) : ∃ b, Label A r m x b := by
    induction p with
    | nil => exact ⟨_,.root⟩
    | step _ e ih =>
      obtain ⟨_,k⟩ := ih
      exact ⟨_,k.cross e⟩
  have eq (x b) (l : Label A r m x b) : c x = b := by
    cases b
    · exact decide_eq_false (fun t => by have := label_unique h l t; contradiction)
    · exact decide_eq_true l
  refine ⟨c,?_⟩
  intro u v e
  obtain ⟨b,l⟩ := has _ (h.spans u (h.present _ _ e).1)
  rw [eq _ _ l,eq _ _ (l.cross e)]
  simp

end Reach.Arbo
