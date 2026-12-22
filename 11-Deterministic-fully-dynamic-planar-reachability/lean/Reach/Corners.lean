module
public import Reach.Cuts
public import Reach.Residue
public import Reach.Load

@[expose] public section

/-! Completion of the small-level connectivity argument on finite maps
with vertex degrees at most three. -/
namespace Reach.Flux
open Portal
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}

def close (d : Ends F E) (L : List E) (x y : F) := x = y ∨ whole d L x y

theorem close.symm {x y : F} (m : close d L x y) : close d L y x := by
  rcases m with k|⟨e,h,j⟩
  · exact .inl k.symm
  · exact .inr ⟨e,h,j.symm⟩

theorem triangle {x y z a b : F} (xy : close d L x y) (yz : close d L y z)
    (zx : close d L z x) (f : a = x ∨ a = y ∨ a = z) (g : b = x ∨ b = y ∨ b = z) :
    close d L a b := by
  rcases f with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    first | exact .inl rfl | exact xy | exact xy.symm | exact yz |
      exact yz.symm | exact zx | exact zx.symm

theorem either {x y a : F} {e : E} (j : joins d e x y) (h : meets d e a) :
    a = x ∨ a = y := by
  unfold meets at h
  rcases j with q|q <;> rw [q] at h
  · exact h
  · exact h.symm

theorem small_walk {x : F} {e f : E} {a b : F} {l : List E}
    (cycle : Walk d x x l) (few : l.length ≤ 3) (sub : l ⊆ L)
    (i : e ∈ l) (j : f ∈ l) (u : meets d e a) (v : meets d f b) : close d L a b := by
  have link (r : E) (y z : F) (k : joins d r y z) (m : r ∈ L) : close d L y z :=
    .inr ⟨r,m,k⟩
  cases cycle with
  | nil => contradiction
  | @step _ y _ r rest p path =>
    have xy := link r x y p (sub (.head _))
    cases path with
    | nil =>
      simp only [List.mem_singleton] at i j
      subst e f
      have eq1 := either p u
      have eq2 := either p v
      exact .inl ((eq1.elim id id).trans (eq2.elim id id).symm)
    | @step _ z _ s more q path =>
      have yz := link s y z q (sub (.tail _ (.head _)))
      cases path with
      | nil =>
        have endpoints (t : E) (w : F) (m : t ∈ [r,s]) (h : meets d t w) : w = x ∨ w = y := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl|rfl
          · exact either p h
          · exact (either q h).symm
        exact triangle xy xy.symm (.inl rfl) ((endpoints _ _ i u).imp_right Or.inl)
          ((endpoints _ _ j v).imp_right Or.inl)
      | @step _ w _ t more k path =>
        have zw := link t z w k (sub (.tail _ (.tail _ (.head _))))
        cases path with
        | nil =>
          have ends (f : E) (v : F) (m : f ∈ [r,s,t]) (h : meets d f v) :
              v = x ∨ v = y ∨ v = z := by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl|rfl|rfl
            · exact (either p h).imp_right Or.inl
            · exact .inr (either q h)
            · exact (either k h).symm.imp_right Or.inr
          exact triangle xy yz zw (ends _ _ i u) (ends _ _ j v)
        | step => simp at few

variable [DecidableEq V] [DecidableEq F] [DecidableEq E]
    {U : List V} {W : List F}

def Cubic (p : Ends V E) (L : List E) := ∀ v, (star p v L).length ≤ 3

theorem Sphere.input (s : Sphere p d L U W) (sub : Cubic p L) :
    BondInput (whole d L) (endpoint d L) (contact p) where
  edge := fun _ _ => ⟨fun ⟨e,m,j⟩ => ⟨e,m,j⟩,fun ⟨e,m,j⟩ => ⟨e,m,j⟩⟩
  bond := fun _ => Flux.bond s.dual.plane
  corner := by
    intro S a b i j touch
    obtain ⟨v,m,n⟩ := touch
    obtain ⟨x,l,walk,perm⟩ := s.around v
    have mem (e : E) := (perm.mem_iff (a := e)).trans (star_mem p v L e)
    have h : l.length ≤ 3 := by rw [perm.length_eq]; exact sub v
    obtain ⟨ma,da⟩ := cross_edge i
    obtain ⟨mb,db⟩ := cross_edge j
    exact small_walk walk h (fun _ k => ((mem _).mp k).1)
      ((mem _).mpr ⟨ma,m⟩) ((mem _).mpr ⟨mb,n⟩) da db

theorem Sphere.portal (s : Sphere p d L U W) (sub : Cubic p L)
    {r : F} {level : F → Nat} {i R : Nat} {f : F → F}
    (lev : Levels (whole d L) r level) (l : i < R) (fix : ∀ x, f (f x) = f x)
    (lvl : ∀ x, level (f x) = level x)
    (fiber : ∀ x y, f x = f y → Path (fun u v => whole d L u v ∧ f u = f v) x y)
    (same : ∀ u v, whole d L u v → level u % R = i → level u = level v → f u = f v) :
    ∃ A, Ready (whole d L) A (fun x => f x = x) level f r R := by
  have sym : Undir (whole d L) := fun _ _ ⟨e,m,j⟩ => ⟨e,m,j.symm⟩
  exact ready_init sym lev (from_buckets (s.input sub) sym lev l fix lvl fiber same)

end Reach.Flux
