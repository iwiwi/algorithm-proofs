module
public import Planar.SDict

@[expose] public section

namespace Planar.SCPU
open QCircuit Cell
open scoped Classical
variable {A : Type} {R : A → A → Prop} {x y z : A} {j k : Nat}

def Wave (R : A → A → Prop) (x : A) : Nat → A → Prop
  | 0,y => y = x
  | k+1,y => Wave R x k y ∨ ∃ z, Wave R x k z ∧ R z y

def Reach (R : A → A → Prop) (x y : A) :=
  ∀ P : A → Prop, (∀ a b, P a → R a b → P b) → P x → P y

theorem Reach.start : Reach R x x := fun _ _ t => t
theorem Reach.more (m : Reach R x y) (e : R y z) : Reach R x z :=
  fun P g p => g _ _ (m P g p) e

theorem Wave.start : Wave R x k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact .inl ih

theorem Wave.mono (m : Wave R x j y) (h : j ≤ k) : Wave R x k y := by
  induction h with
  | refl => exact m
  | step _ ih => exact .inl ih

theorem Wave.reach (m : Wave R x j y) : Reach R x y := by
  induction j generalizing y with
  | zero => exact (show y = x from m).symm ▸ Reach.start
  | succ k ih =>
    rcases m with v|⟨z,w,e⟩
    · exact ih v
    · exact (ih w).more e

theorem Dict.increment (d : Dict A) {p q : A → Prop} (sub : ∀ v, p v → q v)
    (u : q x) (v : ¬p x) :
    (d.menu.kept p).length + 1 ≤ (d.menu.kept q).length := by
  apply le_subset (xs:=x::d.menu.kept p)
  · refine List.nodup_cons.mpr ⟨?_,d.uniq.filter _⟩
    exact fun h => v (of_decide_eq_true (List.mem_filter.mp h).2)
  · intro a ma
    apply List.mem_filter.mpr
    refine ⟨d.full a,decide_eq_true ?_⟩
    rcases List.mem_cons.mp ma with rfl|m
    · exact u
    · exact sub a (of_decide_eq_true (List.mem_filter.mp m).2)

theorem Reach.growth (d : Dict A) (h : Reach R x y) (no : ¬Wave R x k y) :
    k+1 ≤ (d.menu.kept (Wave R x k)).length := by
  induction k with
  | zero =>
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨d.full x,decide_eq_true Wave.start⟩)
  | succ k ih =>
    have missed : ¬Wave R x k y := fun e => no (.inl e)
    have out : ∃ u v, Wave R x k u ∧ R u v ∧ ¬Wave R x k v := by
      apply Classical.byContradiction
      intro none
      exact missed (h _ (fun a b m e => Classical.byContradiction fun r => none ⟨a,b,m,e,r⟩)
        Wave.start)
    obtain ⟨a,b,m,e,r⟩ := out
    exact Nat.le_trans (Nat.succ_le_succ (ih missed))
      (d.increment (fun _ g => .inl g) (.inr ⟨a,m,e⟩) r)

theorem Reach.iff_wave (d : Dict A) : Reach R x y ↔ Wave R x d.size y := by
  refine ⟨fun h => Classical.byContradiction fun no => ?_,Wave.reach⟩
  have lim : (d.menu.kept (Wave R x d.size)).length ≤ d.size := List.length_filter_le ..
  exact Nat.not_succ_le_self _ (Nat.le_trans (h.growth d no) lim)

namespace Dict
noncomputable def wave (d : Dict A) (R : A → A → Prop) (x : A) (j : Nat) :=
  d.record (fun y => bit (decide (Wave R x j y)))
end Dict
end Planar.SCPU

namespace Planar.SCPU.Ctx
open Cell
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {A : I → Type}
    {d : ∀ i, Dict (A i)} {R : ∀ i, A i → A i → Prop}
    {x y : ∀ i, A i} {k : I → Nat} {p : I → Prop}

def Adj (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) (R : ∀ i, A i → A i → Prop) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x y : ∀ j, A (f j)⦄,
    Access G H f → H.Idx (fun j => (d (f j)).key (x j)) →
    H.Idx (fun j => (d (f j)).key (y j)) → H.Check (fun j => R (f j) (x j) (y j))

theorem Adj.pull (a : G.Adj d R) (h : Access G H f) :
    H.Adj (A:=fun j => A (f j)) (fun j => d (f j)) (fun j => R (f j)) :=
  fun ⦃_ _ _ _ _⦄ v m n => a (h.comp v) m n

theorem Adj.run (a : G.Adj d R) (m : G.Idx (fun i => (d i).key (x i)))
    (n : G.Idx (fun i => (d i).key (y i))) : G.Check (fun i => R i (x i) (y i)) :=
  a (Access.refl G) m n

theorem Adj.table (a : G.Adj d R) (e : G.Enum d) (u : G.Idx (fun i => (d i).key (x i)))
    (m : G.Idx k) :
    G.Paid (fun i => (d i).wave (R i) (x i) (k i)) k := by
  let g i := (d i).wave (R i) (x i)
  apply linear m g
  · apply e.tab
    change (G.each d).Check (fun j => Wave (R j.i) (x j.i) 0 j.x)
    exact (e.pull e.access).eq e.idx (u.pull e.access)
  · let H := withPrev G k g
    have h : Access G H Place.i := withPrev_access ..
    have s := e.pull h
    apply s.tab
    let M := H.each (fun i => d i.i)
    change M.Check (fun j => Wave (R j.i.i) (x j.i.i) (j.i.j+1) j.x)
    have prev := withPrev_cell G k g
    have old : M.Check (fun j => Wave (R j.i.i) (x j.i.i) j.i.j j.x) :=
      Fast.digit (G:=M) (d:=fun j => d j.i.i) (x:=fun j => j.x)
        (u:=fun j y => bit (decide (Wave (R j.i.i) (x j.i.i) j.i.j y))) (prev.pull s.access) s.idx
    refine old.or ((s.pull s.access).search
      (fun j z => Wave (R j.i.i) (x j.i.i) j.i.j z ∧ R j.i.i z j.x) ?_)
    have w := s.pull s.access
    have t := s.access.comp w.access
    exact Check.and (Fast.digit (G:=M.each (fun j => d j.i.i)) (d:=fun j => d j.i.i.i) (x:=fun j => j.x)
      (u:=fun j y => bit (decide (Wave (R j.i.i.i) (x j.i.i.i) j.i.i.j y))) (prev.pull t) w.idx)
      (a (h.comp t) w.idx (s.idx.pull w.access))

theorem Adj.wave (a : G.Adj d R) (e : G.Enum d) (u : G.Idx (fun i => (d i).key (x i)))
    (v : G.Idx (fun i => (d i).key (y i))) (m : G.Idx k) (w : G.Small k) :
    G.Check (fun i => Wave (R i) (x i) (k i) (y i)) :=
  Fast.digit (u:=fun i z => bit (decide (Wave (R i) (x i) (k i) z))) (d:=d)
    ((a.table e u m).quick w) v

theorem Adj.reach (a : G.Adj d R) (e : G.Enum d) (u : G.Idx (fun i => (d i).key (x i)))
    (v : G.Idx (fun i => (d i).key (y i))) : G.Check (fun i => Reach (R i) (x i) (y i)) :=
  (a.wave e u v e.size e.few).same (fun i => (Reach.iff_wave (d i)).symm)

end Planar.SCPU.Ctx
