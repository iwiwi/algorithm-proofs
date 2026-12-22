module
public import Reach.Initial
public import Reach.Contraction

@[expose] public section

/-! From parent-arc lists to the number of exposed ends of a cluster.
Budgets over a type mean a bounding list, which may contain duplicates.
DualSeparation is the explicitly named planar duality input. -/
namespace Reach

def Budget {E : Type} (P : E → Prop) (n : Nat) : Prop :=
  ∃ L : List E, L.length ≤ n ∧ ∀ e, P e → e ∈ L

namespace Budget
variable {E : Type} {P Q : E → Prop} {m n : Nat}

theorem sub (a : Budget P m) (b : m ≤ n) (q : ∀ e, Q e → P e) : Budget Q n := by
  obtain ⟨l,k,f⟩ := a
  exact ⟨l,Nat.le_trans k b,fun e h => f e (q e h)⟩

theorem union (a : Budget P m) (b : Budget Q n) :
    Budget (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨l,k,f⟩ := a
  obtain ⟨r,j,g⟩ := b
  exact ⟨l++r,by rw [List.length_append]; omega,fun x h =>
    List.mem_append.mpr (h.imp (f x) (g x))⟩

theorem many {I : Type} (L : List I) (F : I → E → Prop)
    (h : ∀ i, i ∈ L → Budget (F i) n) :
    Budget (fun e => ∃ i, i ∈ L ∧ F i e) (L.length*n) := by
  induction L with
  | nil =>
    refine ⟨[],by simp,?_⟩
    rintro e ⟨i,hi,_⟩
    simp at hi
  | cons x xs ih =>
    have one := h x (by simp)
    have rest := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    refine (one.union rest).sub (by rw [List.length_cons,Nat.succ_mul,Nat.add_comm]; exact Nat.le_refl _) ?_
    rintro e ⟨i,j,k⟩
    rcases List.mem_cons.mp j with rfl | j
    · exact .inl k
    · exact .inr ⟨_,j,k⟩

end Budget

namespace Portal
variable {V E : Type} {D A : Rel V} {d : V → Nat} {f : V → V} {r : V} {on : PredV V}
  {s t : V} {R : Nat}

theorem Guards.step [DecidableEq V] (h : Guards D d f R) (s t : V) :
    Guards D d (newRep f s t) R := by
  intro x y e
  obtain ⟨k,S,p,b,l,u,a,c⟩ := h _ _ e
  exact ⟨k,S,p,b.step s t,l,u,a,c⟩

structure Ready (D A : Rel V) (on : PredV V) (d : V → Nat) (f : V → V)
    (r : V) (R : Nat) : Prop where
  tree : Quotient D A on d f r
  guard : Guards D d f R

theorem ready_init (symmetric : ∀ x y, D x y → D y x)
    (lev : Levels D r d) (gate : Setup D d f R) :
    ∃ A, Ready D A (fun x => f x = x) d f r R := by
  obtain ⟨a,h⟩ := initial lev gate
  exact ⟨a,h,guards symmetric lev gate⟩

theorem Ready.update [DecidableEq V] (base : Ready D A on d f r R)
    (e : D s t) (rev : D t s) (ne : f s ≠ f t) (low : d (f s) ≤ d (f t)) :
    Ready D (Arbo.contract A (f s) (f t)) (Arbo.smaller on (f t))
      d (newRep f s t) r R :=
  ⟨base.tree.step e rev ne low,base.guard.step s t⟩

/-- For every nonreserved edge in the load of a tree edge, cutting its
dual tree edge separates the two dual ends of the tree edge. The reserve
consists of the tree edge itself and the fixed portal forest. -/
def DualSeparation (A : Rel V) (f : V → V) (s t : V)
    (tag : V × V → E) (reserved : List E) (load : E → Prop) :=
  ∀ e, load e → e ∉ reserved → ∃ color : V → Bool,
    color (f s) ≠ color (f t) ∧
    ∀ x y, A x y → tag (x,y) ≠ e → color x = color y

theorem same_color {L : List (V × V)} {a b : V} (tag : V × V → E)
    (path : Path (paid A L) a b) (color : V → Bool)
    (eq : ∀ x y, A x y → tag (x,y) ≠ e → color x = color y)
    (miss : e ∉ L.map tag) : color a = color b := by
  induction path with
  | nil => rfl
  | @step u v _ arc ih =>
    refine ih.trans (eq _ _ arc.1 ?_)
    exact fun h => miss (List.mem_map.mpr ⟨(u,v),arc.2,h⟩)

theorem Ready.load (base : Ready D A on d f r R) (pair : D s t)
    {tag : V × V → E} {reserved : List E} {load : E → Prop}
    (dual : DualSeparation A f s t tag reserved load) :
    Budget load (reserved.length + 2*R) := by
  obtain ⟨k,S,p,b,l,u,a,c⟩ := base.guard _ _ pair
  obtain ⟨L,len,sl,tl⟩ := stretch base.tree b l u a c
  refine ⟨reserved ++ L.map tag,by rw [List.length_append,List.length_map]; omega,?_⟩
  intro e he
  by_cases rm : e ∈ reserved
  · exact List.mem_append.mpr (.inl rm)
  obtain ⟨color,ne,eq⟩ := dual e he rm
  apply List.mem_append.mpr
  right
  by_cases get : e ∈ L.map tag
  · exact get
  exact False.elim (ne ((same_color tag sl color eq get).symm.trans (same_color tag tl color eq get)))

end Portal

namespace Boundary
variable {V E : Type}

/-- allow both directions of every edge in a route -/
def travel (ends : E → V × V) (ok : E → Prop) : Rel V :=
  fun u v => ∃ e, ok e ∧ (ends e = (u,v) ∨ ends e = (v,u))

def cut (ends : E → V × V) (inside : V → Bool) (e : E) :=
  inside (ends e).1 ≠ inside (ends e).2

theorem find_edge {ends : E → V × V} {ok : E → Prop} {a b : V}
    (inside : V → Bool) (path : Path (travel ends ok) a b)
    (ne : inside a ≠ inside b) : ∃ e, ok e ∧ cut ends inside e := by
  induction path with
  | nil => exact False.elim (ne rfl)
  | @step x y _ arc ih =>
    by_cases h : inside a = inside x
    · obtain ⟨e,oe,eq⟩ := arc
      have diff : inside x ≠ inside y := fun same => ne (h.trans same)
      refine ⟨e,oe,?_⟩
      unfold cut
      rcases eq with eq | eq
      · rw [eq]; exact diff
      · rw [eq]; exact diff.symm
    · exact ih h

/-- The old forest is part of the completed one. The new edges can be
arbitrary, including links between originally distinct components. -/
theorem exposed (ends : E → V × V) (inside : V → Bool)
    (old new forest : E → Prop) (load : E → E → Prop) (k w u : Nat)
    (route : ∀ e, old e →
      Path (travel ends (fun t => forest t ∧ load t e)) (ends e).1 (ends e).2)
    (width : ∀ t, forest t → Budget (load t) w)
    (small : Budget (fun t => forest t ∧ cut ends inside t) k)
    (added : Budget new u) :
    Budget (fun e => (old e ∨ new e) ∧ cut ends inside e) (k*w + u) := by
  obtain ⟨L,ll,hit⟩ := small
  let F := fun t e => forest t ∧ load t e
  have all : ∀ t, t ∈ L → Budget (F t) w := by
    intro t _
    by_cases h : forest t
    · exact (width _ h).sub (Nat.le_refl _) (fun _ v => v.2)
    · exact ⟨[],Nat.zero_le _,fun _ v => False.elim (h v.1)⟩
  refine ((Budget.many L F all).union added).sub
    (Nat.add_le_add_right (Nat.mul_le_mul_right w ll) _) ?_
  rintro e ⟨oe|ne,cross⟩
  · obtain ⟨t,⟨ft,lt⟩,ct⟩ := find_edge _ (route e oe) cross
    exact .inl ⟨t,hit _ ⟨ft,ct⟩,ft,lt⟩
  · exact .inr ne

end Boundary
end Reach
