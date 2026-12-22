module
public import Reach.PlanarLabels
public import Reach.Residue
public import Reach.Levels

@[expose] public section

/-! Breadth-first strips with a sparse boundary and at most one vertex at each depth of an ancestor path. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v : V} {h i a b R : Nat} {P Q : PredV V}

def lip (G : Rel V) (d : V → Nat) := ∀ u v, G u v → d u ≤ d v + 1

theorem distance_tree (s : both G) (k : linked G) (a : endAt G r) :
    ∃ T d, Span G T r d ∧ lip G d := by
  let d := fun v => least (Portal.Distance G r v)
  have t (x) (m : endAt G x) : Portal.Distance G r x (d x) :=
    least_has (Portal.has_length (k _ _ a m))
  have l : lip G d := fun x y e => least_le ((t _ (s.at_right e)).step (s e))
  have z : d r = 0 := Nat.eq_zero_of_le_zero (least_le Portal.Distance.nil)
  have q (v) (m : endAt G v) (n : v ≠ r) : ∃ u, G u v ∧ d u < d v ∧ True := by
    have p := t v m
    generalize h : d v = i at p
    cases p with
    | nil => exact (n rfl).elim
    | @step u v j b e =>
      have w : d u ≤ j := least_le b
      exact ⟨u,e,by omega,trivial⟩
  obtain ⟨T,p,_⟩ := construct_span d (F:=fun _ _ => True) a z q
  exact ⟨T,d,p,l⟩

def mark (G : Rel V) (d : V → Nat) (R i : Nat) :=
  fun v => endAt G v ∧ d v % R = i

theorem sparse_boundary [Listed V] (G : Rel V) (d : V → Nat) (pos : 0 < R) :
    ∃ i, i < R ∧ R * size (mark G d R i) ≤ size (endAt G) := by
  obtain ⟨l,q⟩ := listing (endAt G)
  obtain ⟨i,k,b⟩ := Portal.sparse l d pos
  have u : Lists (mark G d R i) (Portal.bucket l d R i) :=
    ⟨q.1.filter _,fun v => by simp [Portal.bucket,mark,q.2]⟩
  exact ⟨i,k,by rwa [u.size_eq,q.size_eq]⟩

def strip (d : V → Nat) (a b : Nat) := fun v => a ≤ d v ∧ d v < b

structure Band (d : V → Nat) (R i a b : Nat) : Prop where
  left : a = 0 ∨ (a-1) % R = i
  right : b % R = i
  width : b ≤ a + R

theorem strip_of (d : V → Nat) (u : V) (l : i < R) (off : d u % R ≠ i) :
    ∃ a b, Band d R i a b ∧ strip d a b u := by
  by_cases low : d u < i
  · exact ⟨0,i,⟨.inl rfl,Nat.mod_eq_of_lt l,by omega⟩,Nat.zero_le _,low⟩
  let c := i + R*((d u-i)/R)
  have e : c % R = i := by unfold c; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  have f : d u ≠ c := fun t => off (t.symm ▸ e)
  have r := Nat.div_add_mod (d u-i) R
  have p := Nat.mod_lt (d u-i) (show 0 < R by omega)
  refine ⟨c+1,c+R,⟨.inr e,?_,by omega⟩,?_,?_⟩
  · rwa [Nat.add_mod_right]
  · unfold c at *; omega
  unfold c at *; omega

theorem Band.stay (bnd : Band d R i a b) (s : both G) (l : lip G d)
    (e : G u v) (k : strip d a b u) (n : ¬mark G d R i v) : strip d a b v := by
  have h := l _ _ e
  have q := l _ _ (s e)
  have m : d v % R ≠ i := fun f => n ⟨s.at_right e,f⟩
  have j : d v ≠ b := fun t => m (t.symm ▸ bnd.right)
  have w : a=0 ∨ d v ≠ a-1 := bnd.left.imp_right (fun u t => m (t.symm ▸ u))
  unfold strip at *
  omega

end Reach.Paths
