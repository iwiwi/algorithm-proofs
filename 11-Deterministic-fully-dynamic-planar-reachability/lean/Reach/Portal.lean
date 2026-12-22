module
public import Reach.Arbo

@[expose] public section

/-! Bounding an original dual edge in the quotient after any number of
contractions. The rank of a representative never increases. No bound on
the number of contractions occurs in the theorem. -/
namespace Reach.Portal
variable {V : Type} {D A : Rel V} {d : V → Nat} {rep : V → V}
  {on : PredV V} {r x y p : V} {h R : Nat} {S : PredV V}

/-- D is symmetric in applications. Fibers are connected using original
dual edges. A is oriented from the root. -/
structure Quotient (D A : Rel V) (on : PredV V) (d : V → Nat)
    (rep : V → V) (r : V) : Prop where
  arbo : Arbo.Tree A r on d
  active : ∀ x, on (rep x)
  fix : ∀ x, on x → rep x = x
  rank : ∀ x, d (rep x) ≤ d x
  fiber : ∀ x y, rep x = rep y →
    Path (fun a b => D a b ∧ rep a = rep b) x y
  behind : ∀ x y, A x y → ∃ u v, D v u ∧ rep u = x ∧ rep v = y

/-- S is one connected component of the part at levels >= h. The selected
vertices of S at exactly h have already been joined by portal edges. -/
structure Layer (D : Rel V) (d : V → Nat) (rep : V → V)
    (h : Nat) (S : PredV V) (p : V) : Prop where
  lower : ∀ x, S x → h ≤ d x
  gate : ∀ x, S x → d x = h → rep x = rep p
  down : ∀ x y, S x → h < d x → D x y → S y

theorem Layer.above (b : Layer D d rep h S p) (sx : S x) (ne : rep x ≠ rep p) :
    h < d x := Nat.lt_of_le_of_ne (b.lower _ sx) (fun e => ne (b.gate _ sx e.symm))

theorem Layer.stay (b : Layer D d rep h S p) (q : Quotient D A on d rep r)
    (sx : S x) (ne : rep x ≠ rep p) (eq : rep x = rep y) : S y := by
  have reach := q.fiber _ _ eq
  suffices ∀ z, Path (fun a c => D a c ∧ rep a = rep c) x z →
        S z ∧ rep x = rep z from (this _ reach).1
  intro z path
  induction path with
  | nil => exact ⟨sx,rfl⟩
  | @step u v _ e ih =>
    have n : rep u ≠ rep p := fun e => ne (ih.2.trans e)
    exact ⟨b.down _ _ ih.1 (b.above ih.1 n) e.1,ih.2.trans e.2⟩

theorem previous (b : Layer D d rep h S p) (q : Quotient D A on d rep r)
    (e : A x y) (hy : S y) (ne : y ≠ rep p) :
    x = rep p ∨ S x := by
  obtain ⟨u,v,dvu,ux,vy⟩ := q.behind _ _ e
  have ny : rep y ≠ rep p := by rwa [q.fix _ (q.arbo.present _ _ e).2]
  have sv := b.stay q hy ny ((q.fix _ (q.arbo.present _ _ e).2).trans vy.symm)
  have su := b.down _ _ sv (b.above sv (by rwa [vy])) dvu
  by_cases eq : x = rep p
  · exact .inl eq
  exact .inr (b.stay q su (by rwa [ux]) (ux.trans (q.fix _ (q.arbo.present _ _ e).1).symm))

/-- A path is paid by a list of actual parent arcs. -/
def paid (A : Rel V) (L : List (V × V)) : Rel V :=
  fun x y => A x y ∧ (x,y) ∈ L

theorem climb_active (q : Quotient D A on d rep r) (b : Layer D d rep h S p)
    (x : V) (ax : on x) (sx : S x) :
    ∃ L, Path (paid A L) (rep p) x ∧ L.length + h ≤ d x := by
  have aux : ∀ m, ∀ y, d y = m → on y → S y →
      ∃ L, Path (paid A L) (rep p) y ∧ L.length + h ≤ d y := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro y dy ay sy
      by_cases eq : y = rep p
      · exact ⟨[],eq ▸ .nil, by simpa using b.lower _ sy⟩
      have hd := b.above sy (by rwa [q.fix y ay])
      have yr : y ≠ r := by
        intro t
        rw [t, q.arbo.zero] at hd
        omega
      obtain ⟨z,e,_⟩ := (q.arbo.last ay).resolve_left yr
      have lt := q.arbo.strict _ _ e
      rcases previous b q e sy eq with g | st
      · subst z
        exact ⟨[(rep p,y)],.edge ⟨e,by simp⟩,by simp; omega⟩
      obtain ⟨L,path,bound⟩ := ih (d z) (by omega) z rfl (q.arbo.present _ _ e).1 st
      refine ⟨(z,y)::L,?_,by simp; omega⟩
      have sub : Path (paid A ((z,y)::L)) (rep p) z :=
        path.expand (fun _ _ k => .edge ⟨k.1,List.mem_cons_of_mem _ k.2⟩)
      exact sub.step ⟨e,by simp⟩
  exact aux _ x rfl ax sx

theorem climb (q : Quotient D A on d rep r) (b : Layer D d rep h S p)
    (sx : S x) (near : d x ≤ h + R) :
    ∃ L, Path (paid A L) (rep p) (rep x) ∧ L.length ≤ R := by
  by_cases eq : rep x = rep p
  · rw [eq]
    exact ⟨[],.nil,Nat.zero_le _⟩
  have stay := b.stay q sx eq (q.fix _ (q.active x)).symm
  obtain ⟨L,path,le⟩ := climb_active q b _ (q.active x) stay
  exact ⟨L,path,by have := q.rank x; omega⟩

theorem stretch (q : Quotient D A on d rep r) (b : Layer D d rep h S p)
    (sx : S x) (sy : S y) (near : d x ≤ h + R) (near' : d y ≤ h + R) :
    ∃ L : List (V × V), L.length ≤ 2*R ∧
      Path (paid A L) (rep p) (rep x) ∧ Path (paid A L) (rep p) (rep y) := by
  obtain ⟨l,a,la⟩ := climb q b sx near
  obtain ⟨m,c,mc⟩ := climb q b sy near'
  refine ⟨l++m,by rw [List.length_append]; omega,?_,?_⟩
  · exact a.expand (fun _ _ e => .edge ⟨e.1,List.mem_append.mpr (.inl e.2)⟩)
  · exact c.expand (fun _ _ e => .edge ⟨e.1,List.mem_append.mpr (.inr e.2)⟩)

end Reach.Portal
