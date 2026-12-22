module
public import Reach.Minor
public import Reach.Holes

@[expose] public section

/-! Derive the number of boundary circles from a finite Euler map. A
crossing incidence lies in a specific face after contraction. All far ends
of a connected outside piece give that same face. -/
namespace Reach.Flux
open Boundary

variable {V F J E : Type} {p : Ends V E} {d : Ends F E} {L : List E}
    {keep : E → Bool} {i : F → J} {inside : V → Bool} {a b : F}
    {t : PredV E} {x y : V}

theorem path_same (h : Collapse d L keep i)
    (r : Path (links d (fun e => e ∈ L ∧ keep e = false)) a b) : i a = i b := by
  induction r with
  | nil => rfl
  | step _ e ih =>
    obtain ⟨e,m,j⟩ := e
    have eq := h.along _ m.1 m.2
    apply ih.trans
    rcases j with g|g <;> rw [g] at eq
    · exact eq
    · exact eq.symm

def internal (p : Ends V E) (side : Signal V) : Signal E :=
  fun e => side (p e).1 && side (p e).2

theorem erased {e : E} (out : inside x = false) (touch : meets p e x) :
    internal p inside e = false := by
  rcases touch with rfl|rfl <;> simp [internal,out]

variable [DecidableEq V]

theorem around_outside (rot : Rotation p d L) (h : Collapse d L (internal p inside) i)
    (out : inside x = false) (u : incident p d L x a) (v : incident p d L x b) : i a = i b :=
  path_same h (rot.around (fun _ m k => ⟨m,erased out k⟩) u v)

theorem same_exterior (rot : Rotation p d L) (h : Collapse d L (internal p inside) i)
    (sub : ∀ e, t e → e ∈ L)
    (out : inside x = false) (r : Path (exterior p t inside) x y)
    (u : incident p d L x a) (v : incident p d L y b) : i a = i b := by
  induction r generalizing b with
  | nil => exact around_outside rot h out u v
  | @step x y _ q ih =>
    obtain ⟨⟨e,m,j⟩,_,off⟩ := q
    obtain ⟨l,r⟩ := meet_edge (show joins p e x y from j)
    exact (ih (b := (d e).1) ⟨e,sub _ m,l,.inl rfl⟩).trans
      (around_outside rot h off ⟨e,sub _ m,r,.inl rfl⟩ v)

omit [DecidableEq V] in
theorem at_far {e : E} (m : e ∈ L) (inside : V → Bool) (p : Ends V E) (d : Ends F E) :
    incident p d L (far p inside e) (d e).1 := by
  exact ⟨e,m,by unfold far; split <;> simp [meets],.inl rfl⟩

omit [DecidableEq V] in
theorem flip_cross {e : E} (route : Path (links p t) (p e).1 (p e).2) (inside : V → Bool) :
    Path (travel p t) (Boundary.near p inside e) (far p inside e) := by
  unfold Boundary.near far
  split
  · exact route
  · exact reverse route

def faceOf (d : Ends F E) (i : F → J) (e : E) : J := i (d e).1

theorem face_bound {k : Nat} (rot : Rotation p d L) (h : Collapse d L (internal p inside) i)
    (sub : ∀ e, t e → e ∈ L) (connect : ∀ e, e ∈ L → Path (links p t) (p e).1 (p e).2)
    (adjacent : Budget (fun e => t e ∧ cut p inside e) k) :
    Budget (fun f => ∃ e, e ∈ L ∧ cut p inside e ∧ faceOf d i e = f) k := by
  apply holes (fun e => e ∈ L) t p inside (faceOf d i) sub
    (fun _ m _ => flip_cross (connect _ m) inside) _ adjacent
  intro e j m n ce _ r
  unfold faceOf
  exact same_exterior rot h sub (split_ends ce).2 r (at_far m _ _ _) (at_far n _ _ _)

/-- With all radial edges subdivided, a cut end inside the cluster has
two incident edges before restriction, one of which is erased. -/
theorem degree_two {e f : E} (rot : Rotation p d L)
    (h : Collapse d L keep i) (m : e ∈ L) (deleted : keep e = false)
    (pair : (star p x L).Perm [e,f]) :
    i (d f).1 = faceOf d i e ∧ i (d f).2 = faceOf d i e := by
  obtain ⟨a,l,w,perm⟩ := rot x
  have two := perm.trans pair
  have size := two.length_eq
  cases w with
  | nil => contradiction
  | @step _ b _ s tl j w =>
    cases w with
    | nil => simp at size
    | @step _ c _ t rem k w =>
      have empty : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using size)
      subst rem
      cases w
      have p : s = e ∧ t = f ∨ s = f ∧ t = e := by
        rcases List.mem_cons.mp (two.subset (.head _)) with rfl|q
        · exact .inl ⟨rfl,by simpa using two⟩
        · have g := List.mem_singleton.mp q
          subst s
          exact .inr ⟨rfl,by simpa using (two.trans (List.Perm.swap _ _ _))⟩
      have same := h.along _ m deleted
      unfold faceOf
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases j with j|j <;> rcases k with k|k <;>
        simp_all

end Reach.Flux
