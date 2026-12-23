module

public import Diameter.Walk
public import Diameter.Rotation.Target

@[expose] public section

/-!
# Closing a region by exterior distance matrices

R can be a disjoint union of closed disks. A boundary visit may use any
copy of the vertex in any of the disks. Artificial connector lengths are
only required to dominate the length of a walk in the full graph.
-/

namespace Diameter

variable {V R : Type} {G P : Graph V} {H : Graph R}
  {u v x : V} {i j : R} {a b d : Int}

theorem Walk.one (e : G u v a) : Walk G u v a := by
  simpa using (Walk.step e (Walk.nil v))

theorem Walk.snoc_induction (p : Walk G u v d) (M : V → Int → Prop) (base : M u 0)
    (extend : ∀ x y a b, M x a → G x y b → M y (a+b)) : M v d := by
  have general (s t w) (q : Walk G s t w) (l) (start : M s l) : M t (l+w) := by
    induction q generalizing l with
    | nil => simpa using start
    | @step s r t c w e _ ih =>
      rw [←Int.add_assoc]
      exact ih _ (extend _ _ _ _ start e)
  simpa using general _ _ _ p 0 base

def Simulates (G : Graph V) (H : Graph R) (π : R → V) :=
  ∀ i j a, H i j a → ∃ b, Walk G (π i) (π j) b ∧ b ≤ a

theorem Walk.project (p : Walk H i j d) {π : R → V} (sim : Simulates G H π) :
    ∃ b, Walk G (π i) (π j) b ∧ b ≤ d := by
  induction p with
  | nil => exact ⟨0,.nil _,Int.le_refl _⟩
  | step e _ ih =>
    obtain ⟨a,p,ha⟩ := sim _ _ _ e
    obtain ⟨b,q,hb⟩ := ih
    exact ⟨a+b,p.append q, by omega⟩

/-- Sufficient for keeping only a shortest distance in the matrix. -/
def Attains (H : Graph R) :=
  ∀ i j d, Walk H i j d → ∃ e, Shortest H i j e

theorem Walk.nonnegative (p : Walk G u v d) (h : ∀ x y w, G x y w → 0 ≤ w) : 0 ≤ d := by
  induction p with
  | nil => omega
  | step e _ ih => have := h _ _ _ e; omega

theorem attains_nonnegative (h : ∀ x y w, G x y w → 0 ≤ w) : Attains G := by
  intro x y d p
  let Q := fun n : Nat => Walk G x y (n : Int)
  have hit : Q d.toNat := by
    have := p.nonnegative h
    unfold Q
    rwa [Int.toNat_of_nonneg this]
  obtain ⟨n,hn,best⟩ := Planar.least_witness Q hit
  refine ⟨(n : Int),hn,fun t q => ?_⟩
  have := q.nonnegative h
  have qn : Q t.toNat := by unfold Q; rwa [Int.toNat_of_nonneg this]
  have := best t.toNat qn
  omega

/-- Local edge conditions. Vertices outside the core have exactly one
representative whenever they are incident with an edge. -/
structure Cut (G P : Graph V) (H : Graph R) where
  core : V → Prop
  project : R → V
  unique : ∀ i j, ¬core (project i) → project i = project j → i = j
  retained : ∀ x y w, P x y w → core x ∧ core y ∧ G x y w
  lift : ∀ x y w, G x y w → P x y w ∨
    ∃ i j, project i = x ∧ project j = y ∧ H i j w
  simulate : Simulates G H project

namespace Cut
variable (C : Cut G P H)

def port (i : R) := C.core (C.project i)

/-- The graph searched within a piece, with the distance edges of all holes. -/
def close (x y : V) (w : Int) :=
  P x y w ∨ ∃ i j, C.port i ∧ C.port j ∧ C.project i = x ∧ C.project j = y ∧
    Shortest H i j w

theorem close_sound : Simulates G C.close id := by
  rintro x y w (e|⟨i,j,_,_,rfl,rfl,h⟩)
  · exact ⟨w,.one (C.retained x y w e).2.2,Int.le_refl _⟩
  · exact h.1.project C.simulate

/-- Either the prefix has just returned to the piece or it is still
inside the disk entered at its most recent visit to the piece. -/
def Progress (s x : V) (w : Int) :=
  (C.core x ∧ ∃ l, Walk C.close s x l ∧ l ≤ w) ∨
  (¬ C.core x ∧ ∃ i j l t, C.port i ∧ C.project j = x ∧
     Walk C.close s (C.project i) l ∧ Walk H i j t ∧ l+t ≤ w)

theorem place (opt : Attains H) (p : C.port i) (r : Walk C.close u (C.project i) a)
    (q : Walk H i j b) (le : a+b ≤ d) : C.Progress u (C.project j) d := by
  by_cases hj : C.core (C.project j)
  · obtain ⟨t,short⟩ := opt i j b q
    have e : C.close (C.project i) (C.project j) t :=
      .inr ⟨i,j,p,hj,rfl,rfl,short⟩
    exact .inl ⟨hj,a+t,r.append (.one e),by have := short.2 _ q; omega⟩
  · exact .inr ⟨hj,i,j,a,b,p,rfl,r,q,le⟩

theorem extend (opt : Attains H) (p : C.Progress u x a) (e : G x v b) :
    C.Progress u v (a+b) := by
  rcases C.lift x v b e with pe|⟨i,j,rfl,rfl,he⟩
  · obtain ⟨hx,hv,_⟩ := C.retained x v b pe
    rcases p with ⟨_,l,r,hl⟩|⟨no,_⟩
    · exact .inl ⟨hv,l+b,r.append (.one (.inl pe)),by omega⟩
    · exact (no hx).elim
  · rcases p with ⟨hi,l,r,hl⟩|⟨no,k,t,l,c,hk,eq,r,q,hc⟩
    · exact C.place opt hi r (.one he) (by omega)
    · have ht := C.unique i t no eq.symm
      subst t
      exact C.place opt hk r (q.append (.one he)) (by omega)

theorem follow (opt : Attains H) (start : C.core u) (p : Walk G u v d) :
    C.Progress u v d :=
  p.snoc_induction (C.Progress u) (.inl ⟨start,0,.nil _,Int.le_refl _⟩)
    (fun _ _ _ _ => C.extend opt)

theorem exact_close (opt : Attains H) (start : C.core u) (finish : C.core v) :
    Shortest C.close u v d ↔ Shortest G u v d := by
  have realize {c} (p : Walk G u v c) : ∃ t, Walk C.close u v t ∧ t ≤ c := by
    rcases C.follow opt start p with ⟨_,done⟩|⟨no,_⟩
    · exact done
    · contradiction
  constructor
  · rintro ⟨p,best⟩
    obtain ⟨t,q,ht⟩ := p.project C.close_sound
    have lower (c) (r : Walk G u v c) : d ≤ c := by
      obtain ⟨l,s,le⟩ := realize r
      exact Int.le_trans (best l s) le
    have : d = t := by have := lower t q; omega
    exact ⟨this.symm ▸ q,lower⟩
  · rintro ⟨p,best⟩
    obtain ⟨t,q,ht⟩ := realize p
    have lower (c) (r : Walk C.close u v c) : d ≤ c := by
      obtain ⟨l,s,le⟩ := r.project C.close_sound
      exact Int.le_trans (best l s) le
    have : d = t := by have := lower t q; omega
    exact ⟨this.symm ▸ q,lower⟩

/-- An exact minimum over port copies. Prefixes can have any number of
excursions. Local costs may include artificial perimeter connectors. -/
theorem last_port (opt : Attains H) (start : C.core u) (outside : ¬ C.core (C.project j))
    (p : Shortest G u (C.project j) d) :
    (∃ i a b, C.port i ∧ Shortest G u (C.project i) a ∧ Shortest H i j b ∧ d = a+b) ∧
    (∀ i a b, C.port i → Walk G u (C.project i) a → Walk H i j b → d ≤ a+b) := by
  have lower (i a b) (_ : C.port i) (r : Walk G u (C.project i) a) (s : Walk H i j b) :
      d ≤ a+b := by
    obtain ⟨t,q,le⟩ := s.project C.simulate
    have := p.2 _ (r.append q)
    omega
  refine ⟨?_,lower⟩
  rcases C.follow opt start p.1 with ⟨yes,_⟩|⟨_,i,k,a,b,port,eq,r,s,le⟩
  · contradiction
  have same := C.unique j k outside eq.symm
  subst k
  obtain ⟨l,t,hl⟩ := r.project C.close_sound
  have := lower i l b port t s
  refine ⟨i,l,b,port,⟨t,?_⟩,⟨s,?_⟩,by omega⟩
  · intro c q
    have := lower i c b port q s
    omega
  · intro c q
    have := lower i l c port t q
    omega

end Cut
end Diameter
