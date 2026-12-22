module
public import Reach.Portal

@[expose] public section

/-! The portal hypotheses are preserved by arbitrary contractions of
original edges between different fibers, including non-tree edges. -/
namespace Reach.Portal
variable {V : Type} [DecidableEq V] {D A : Rel V} {d : V → Nat}
  {f : V → V} {on : PredV V} {r s t p : V} {h : Nat} {S : PredV V}

def newRep (f : V → V) (s t : V) (a : V) : V :=
  Arbo.rep (f s) (f t) (f a)

theorem rep_equal (f : V → V) (s t : V) :
    newRep f s t s = newRep f s t t := by
  simp [newRep,Arbo.rep]

theorem fiber_join (q : Quotient D A on d f r) (e : D s t) (rev : D t s)
    (a b : V) (eq : newRep f s t a = newRep f s t b) :
    Path (fun x y => D x y ∧ newRep f s t x = newRep f s t y) a b := by
  let W : Rel V := fun x y => D x y ∧ newRep f s t x = newRep f s t y
  have keep (x y : V) (same : f x = f y) : Path W x y := by
    refine (q.fiber _ _ same).expand ?_
    rintro u v ⟨uv,k⟩
    exact .edge ⟨uv,congrArg (Arbo.rep (f s) (f t)) k⟩
  have st : W s t := ⟨e,rep_equal _ _ _⟩
  have ts : W t s := ⟨rev,(rep_equal _ _ _).symm⟩
  unfold newRep Arbo.rep at eq
  split at eq <;> split at eq
  · rename_i h j
    exact keep _ _ (h.trans j.symm)
  · rename_i h _
    exact ((keep _ _ h).step ts).trans (keep _ _ eq)
  · rename_i _ h
    exact ((keep _ _ eq).step st).trans (keep _ _ h.symm)
  · exact keep _ _ eq

theorem Quotient.step (q : Quotient D A on d f r) (e : D s t) (rev : D t s)
    (ne : f s ≠ f t) (low : d (f s) ≤ d (f t)) :
    Quotient D (Arbo.contract A (f s) (f t)) (Arbo.smaller on (f t)) d
      (newRep f s t) r where
  arbo := q.arbo.contract_ok (q.active _) ne low
  active := by
    intro x
    unfold newRep Arbo.rep
    split
    · exact ⟨q.active _,ne⟩
    · exact ⟨q.active _,by assumption⟩
  fix := by
    rintro x ⟨a,b⟩
    rw [newRep,q.fix x a,Arbo.rep,ite_eq_right b]
  rank := fun x => Nat.le_trans (Arbo.shallow low _) (q.rank x)
  fiber := fiber_join q e rev
  behind := by
    rintro x y ⟨ny,z,arc,rfl⟩
    obtain ⟨u,v,duv,l,h⟩ := q.behind _ _ arc
    exact ⟨u,v,duv,congrArg (Arbo.rep (f s) (f t)) l,by rw [newRep,h,Arbo.rep,ite_eq_right ny]⟩

theorem Layer.step (b : Layer D d f h S p) (s t : V) :
    Layer D d (newRep f s t) h S p where
  lower := b.lower
  gate := fun _ a l => congrArg (Arbo.rep (f s) (f t)) (b.gate _ a l)
  down := b.down

end Reach.Portal
