module
public import Reach.Peel

@[expose] public section

/-! Local incidence and parity around vertices. The only local input is
that the incident dual edges form a cyclic walk, counting a primal loop
twice. This supplies the dual path search at a vertex and cancellation
of every vertex switch on all faces. -/
namespace Reach.Flux
variable {V F E : Type}

inductive Walk (d : Ends F E) : F → F → List E → Prop where
  | nil (x : F) : Walk d x x []
  | step {a b c : F} {e : E} {l : List E} :
      joins d e a b → Walk d b c l → Walk d a c (e::l)

def incident (p : Ends V E) (d : Ends F E) (L : List E) (x : V) (a : F) :=
  ∃ e, e ∈ L ∧ meets p e x ∧ meets d e a

def star [DecidableEq V] (p : Ends V E) (x : V) : List E → List E
  | [] => []
  | e::l => (if (p e).1 = x then [e] else []) ++
            (if (p e).2 = x then [e] else []) ++ star p x l

def Rotation [DecidableEq V] (p : Ends V E) (d : Ends F E) (L : List E) :=
  ∀ x, ∃ a l, Walk d a a l ∧ l.Perm (star p x L)

variable {p : Ends V E} {d : Ends F E} {L : List E}

theorem star_mem [DecidableEq V] (p : Ends V E) (x : V) (L : List E) (e : E) :
    e ∈ star p x L ↔ e ∈ L ∧ meets p e x := by
  induction L with
  | nil => simp [star]
  | cons a l ih =>
    rw [star,List.mem_append,List.mem_append,ih]
    by_cases same : e = a
    · subst e
      split <;> split <;> simp_all [meets] <;> grind
    · split <;> split <;> simp [same]

theorem reverse {S : E → Prop} {a b : F} (r : Path (links d S) a b) : Path (links d S) b a := by
  induction r with
  | nil => exact .nil
  | step _ h ih =>
    obtain ⟨e,allowed,u⟩ := h
    exact (Path.edge ⟨e,allowed,u.symm⟩).trans ih

theorem Walk.reach {S : E → Prop} {a b x : F} {e : E}
    (w : Walk d a b L) (good : ∀ f, f ∈ L → S f) (m : e ∈ L) (h : meets d e x) :
    Path (links d S) a x := by
  induction w with
  | nil => contradiction
  | @step a b c f l conn _ ih =>
    have edge : links d S a b := ⟨f,good _ (.head _),conn⟩
    rcases List.mem_cons.mp m with rfl|mem
    · have eq : x = a ∨ x = b := by
        unfold meets at h
        rcases conn with k|k <;> rw [k] at h
        · exact h
        · exact h.symm
      rcases eq with rfl|rfl
      · exact .nil
      · exact .edge edge
    · exact (Path.edge edge).trans (ih (fun _ t => good _ (.tail _ t)) mem)

theorem Rotation.around [DecidableEq V] (h : Rotation p d L) {x : V} {a b : F}
    {S : E → Prop} (good : ∀ f, f ∈ L → meets p f x → S f)
    (u : incident p d L x a) (v : incident p d L x b) : Path (links d S) a b := by
  obtain ⟨start,l,w,perm⟩ := h x
  have member (e : E) := (perm.mem_iff (a := e)).trans (star_mem p x L e)
  have valid (e : E) (m : e ∈ l) : S e :=
    good _ ((member e).mp m).1 ((member e).mp m).2
  obtain ⟨e,me,pe,de⟩ := u
  obtain ⟨f,mf,pf,df⟩ := v
  exact (reverse (w.reach valid ((member e).mpr ⟨me,pe⟩) de)).trans
    (w.reach valid ((member f).mpr ⟨mf,pf⟩) df)

def ones {E : Type} : Signal E := fun _ => true

theorem Walk.sum [DecidableEq F] {a b : F} (w : Walk d a b L) :
    balance d L ones = plus (unit a) (unit b) := by
  induction w with
  | nil => rw [plus_self]; rfl
  | @step a b c e l p _ ih =>
    rw [balance,show ones e = true from rfl,bit_true,column_pair p,ih,combine]

variable [DecidableEq V] [DecidableEq F]

theorem unit_balance (p : Ends V E) (d : Ends F E) (L : List E) (x : V) :
    balance d L (delta p (unit x)) = balance d (star p x L) ones := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [balance,ih,star,concat,concat]
    by_cases u : (p e).1 = x <;> by_cases v : (p e).2 = x <;>
      simp [u,v,delta,balance,ones,unit,bit_false,left_zero,right_zero,plus_self]

theorem Rotation.unit_zero (h : Rotation p d L) (x : V) :
    balance d L (delta p (unit x)) = zero := by
  obtain ⟨a,l,w,perm⟩ := h x
  rw [unit_balance,← reordered perm,w.sum,plus_self]

omit [DecidableEq V] [DecidableEq F] in
theorem delta_plus (p : Ends V E) (a b : Signal V) :
    delta p (plus a b) = plus (delta p a) (delta p b) := by
  funext e
  simp only [delta,plus,Bool.xor_assoc]
  rw [Bool.xor_left_comm (b (p e).1)]

theorem Rotation.switch (h : Rotation p d L) (c : Signal V) :
    balance d L (delta p c) = zero := by
  let vertices := L.flatMap (fun e => [(p e).1,(p e).2])
  have support (f : E) (m : f ∈ L) :
      (p f).1 ∈ vertices ∧ (p f).2 ∈ vertices :=
    ⟨List.mem_flatMap.mpr ⟨f,m,by simp⟩,List.mem_flatMap.mpr ⟨f,m,by simp⟩⟩
  suffices ∀ U : List V, ∀ k : Signal V,
      (∀ f, f ∈ L → ∀ x, meets p f x → k x = true → x ∈ U) →
       balance d L (delta p k) = zero by
    apply this vertices c
    intro f m x meet _
    rcases meet with rfl|rfl
    · exact (support f m).1
    · exact (support f m).2
  intro U
  induction U with
  | nil =>
    intro k sub
    apply no_flow
    intro e m
    have off (x) (a : meets p e x) : k x = false := by
      have no : ¬k x = true := fun t => List.not_mem_nil (sub e m x a t)
      simpa using no
    simp [delta,off _ (.inl rfl),off _ (.inr rfl)]
  | cons x xs ih =>
    intro k sub
    by_cases yes : k x = true
    · let t := plus k (unit x)
      have vanish := ih t (by
        intro f m v touch on
        by_cases eq : v = x
        · subst v; simp [t,plus,unit,yes] at on
        · have kv : k v = true := by simpa [t,plus,unit,eq] using on
          exact (List.mem_cons.mp (sub _ m _ touch kv)).resolve_left eq)
      unfold t at vanish
      rw [delta_plus,Flux.sum,h.unit_zero,right_zero] at vanish
      exact vanish
    · apply ih k
      intro f m v touch on
      exact (List.mem_cons.mp (sub _ m _ touch on)).resolve_left (fun eq => yes (eq ▸ on))

end Reach.Flux
