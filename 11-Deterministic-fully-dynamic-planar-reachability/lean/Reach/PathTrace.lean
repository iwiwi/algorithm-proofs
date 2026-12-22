module
public import Reach.AlternatingTree

@[expose] public section

/-! Following one separator recursion per terminal. All tests may use paths in the full original component. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v : V} {P : PredV V}

theorem isle_equal (sym : both G) (q : Within G P u v) :
    isle G P u = isle G P v := by
  funext x; apply propext
  exact ⟨fun h => ⟨h.1,((sym.on P).rev q).trans h.2⟩,fun h => ⟨h.1,q.trans h.2⟩⟩

def hit (G : Rel V) (P : PredV V) (u v : V) :=
  ∃ z, P z ∧ Path G u z ∧ Path G z v

theorem off_hit (p : Path G u v) (n : ¬hit G P u v) :
    ¬ P u ∧ ¬ P v ∧ Within (plain G) (compl P) u v := by
  have nu : ¬ P u := fun z => n ⟨_,z,.nil,p⟩
  have nv : ¬ P v := fun z => n ⟨_,z,p,.nil⟩
  refine ⟨nu,nv,?_⟩
  clear nu nv
  induction p with
  | nil => exact .nil
  | @step x y p e ih =>
    have f : ¬ hit G P u x := fun ⟨t,a,k,l⟩ => n ⟨t,a,k,l.step e⟩
    by_cases h : x=y
    · exact h ▸ ih f
    exact (ih f).step ⟨fun m => f ⟨_,m,p,.nil⟩,fun m => n ⟨_,m,p.step e,.nil⟩,h,.inl e⟩

def Traces (G T : Rel V) (A : PredV V) (d : Nat) :=
  ∃ M : V → List V,
    (∀ v, (M v).length ≤ 4*d) ∧
    (∀ v w, w ∈ M v → endAt (plain G) w) ∧
    ∀ u v, A u → A v → Path G u v →
      ∃ w, w ∈ M u ∧ w ∈ M v ∧ hit G (fun z => Path T z w) u v

theorem traces [Listed V] (c : Drawing (plain G)) (s : Span (plain G) T r d)
    (k : Nat) (A : PredV V) (live : ∀ v, A v → endAt (plain G) v) (h : size A < 2^k) :
    Traces G T A k := by
  induction k generalizing A with
  | zero =>
    refine ⟨fun _ => [],fun _ => by simp,(fun _ _ e => by cases e),?_⟩
    intro x y a
    have b : size (fun _ : V => False) < size A :=
      size_lt (fun _ m => m.elim) ⟨x,a,id⟩
    rw [size_empty] at b
    simp at h
    omega
  | succ k ih =>
    obtain ⟨L,f,g,q⟩ := four_paths (A:=A) (p:=id) c s live
    let Z := bundle T L
    let B := fun x => isle (plain G) (compl Z) x
    let C := fun x => A ⋒ B x
    have smaller (x) : Traces G T (C x) k := by
      apply ih _ (fun _ t => live _ t.1)
      have w := q (B x) (isle_region (plain_sym G) _ x) (fun _ t => t.1)
      change 2 * size (C x) ≤ size A at w
      rw [Nat.pow_succ] at h
      omega
    let M := fun S => open Classical in
      if b : Traces G T S k then Classical.choose b else fun _ => []
    have ok (x) : (∀ v, (M (C x) v).length ≤ 4*k) ∧
        (∀ v w, w ∈ M (C x) v → endAt (plain G) w) ∧
        ∀ u v, C x u → C x v → Path G u v →
          ∃ w, w ∈ M (C x) u ∧ w ∈ M (C x) v ∧ hit G (fun z => Path T z w) u v := by
      simp only [M,dite_eq_left (smaller x)]
      exact Classical.choose_spec (smaller x)
    refine ⟨fun x => L ++ M (C x) x,?_,?_,?_⟩
    · intro x
      simp only [List.length_append,f]
      have := (ok x).1 x
      omega
    · intro x w t
      exact (List.mem_append.mp t).elim (g w) ((ok x).2.1 x w)
    intro u v a b p
    by_cases t : hit G Z u v
    · obtain ⟨z,⟨w,l,j⟩,i,o⟩ := t
      exact ⟨w,List.mem_append_left _ l,List.mem_append_left _ l,z,j,i,o⟩
    obtain ⟨m,n,j⟩ := off_hit p t
    have e : C u = C v := congrArg (fun S => A ⋒ S) (isle_equal (plain_sym G) j)
    obtain ⟨w,l,y,o⟩ := (ok u).2.2 _ _ ⟨a,isle_stays m⟩ ⟨b,n,j⟩ p
    rw [e] at y
    exact ⟨w,List.mem_append_right _ l,List.mem_append_right _ y,o⟩

end Reach.Paths
