module

public import Interval.LiveLabels

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


structure Dyed (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (a b : Nat) (t : Table τ) (s : Made τ) (x : Nat) (v : Value τ) : Prop where
  label : ∃ M, Page X M a b s.tree ∧ Labels p f A a b M ∧ M x = some (v.val X)
  size : runs s.tree ≤ runs t.mask + 1
  ht : s.tree.height ≤ t.mask.height + 1
  work : s.steps ≤ 20*(1+t.mask.height+t.full.height)

variable {X : Times τ} {a b : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {t : Table τ} {v : Value τ}

def dyeEnd (t : Table τ) (v : Value τ) : Made τ :=
  let m := border true t.full
  match m.1 with
  | none => ⟨.run (some v),m.2 + 1⟩
  | some k =>
    let pre := Rope.before k t.mask
    let res := Live.merge k pre.tree (.run (some v))
    ⟨res.tree,m.2 + 1 + pre.steps + res.steps⟩

theorem dyeEnd_ok (s : Sheet X p f A a b t) (ok : Safe X (some v))
    (e : explicitMap p (b-1) = some (v.val X)) (m : (v.val X).last ∈ imageOf p A) :
    Dyed X p f A a b t (dyeEnd t v) (b-1) v := by
  have cost := border_time s.full.valid true
  have range := back_run s.full.valid
  have ab := s.full.valid.lt
  obtain ⟨M,mask,labels⟩ := s.mask
  simp only [dyeEnd]
  cases h : (border true t.full).1 <;> rw [h,EndRun] at range
  case none =>
    have lab : Labels p f A a b (fun _ => some (v.val X)) :=
      constant_labels (fun _ ax xb => (range _ ax xb).trans e) m
    refine ⟨⟨_,.run ab ok (fun _ _ _ => rfl),lab,rfl⟩,?_,?_,?_⟩
    · simp [runs]
    · simp [Rope.height]
    · dsimp only; omega
  case some k =>
    obtain ⟨low,ak,kb,mem,same⟩ := range
    have left := mask.left low ak kb
    have right : Page X (fun _ => some (v.val X)) (k.val X) b (.run (some v)) :=
      .run kb ok fun _ _ _ => rfl
    have lab : Labels p f A (k.val X) b (fun _ => some (v.val X)) :=
      constant_labels (fun _ ax xb => (same _ ax xb).trans e) m
    have tag := (labels.restrict (Nat.le_refl _) (Nat.le_of_lt kb)).blend lab
      (fun eq => False.elim (s.full.tight _ mem eq))
    have res := merge_blend low left right
    have := res.leaves
    have := res.ht
    have := res.work
    have := (before_ok low mask.valid ak kb).short
    have := (before_ok low mask.valid ak kb).cost
    have := trim_size k t.mask
    have := runs_pos (Rope.after k t.mask).tree
    refine ⟨⟨_,res.page,tag,?_⟩,?_,?_,?_⟩
    · rw [blend,ite_eq_right (by omega)]
    all_goals simp only [Rope.height,runs] at * <;> omega

def dyeStart (t : Table τ) (v : Value τ) : Made τ :=
  let m := border false t.full
  match m.1 with
  | none => ⟨.run (some v),m.2 + 1⟩
  | some k =>
    let pre := Rope.after k t.mask
    let res := Live.merge k (.run (some v)) pre.tree
    ⟨res.tree,m.2 + 1 + pre.steps + res.steps⟩

theorem dyeStart_ok (s : Sheet X p f A a b t) (ok : Safe X (some v))
    (e : explicitMap p a = some (v.val X)) (m : (v.val X).last ∈ imageOf p A) :
    Dyed X p f A a b t (dyeStart t v) a v := by
  have cost := border_time s.full.valid false
  have range := front_run s.full.valid
  have ab := s.full.valid.lt
  obtain ⟨M,mask,labels⟩ := s.mask
  simp only [dyeStart]
  cases h : (border false t.full).1 <;> rw [h,EndRun] at range
  case none =>
    have lab : Labels p f A a b (fun _ => some (v.val X)) :=
      constant_labels (fun _ ax xb => (range _ ax xb).trans e) m
    refine ⟨⟨_,.run ab ok (fun _ _ _ => rfl),lab,rfl⟩,?_,?_,?_⟩
    · simp [runs]
    · simp [Rope.height]
    · dsimp only; omega
  case some k =>
    obtain ⟨low,ak,kb,mem,same⟩ := range
    have right := mask.right low ak kb
    have left : Page X (fun _ => some (v.val X)) a (k.val X) (.run (some v)) :=
      .run ak ok fun _ _ _ => rfl
    have lab : Labels p f A a (k.val X) (fun _ => some (v.val X)) :=
      constant_labels (fun _ ax xb => (same _ ax xb).trans e) m
    have tag := lab.blend (labels.restrict (Nat.le_of_lt ak) (Nat.le_refl _))
      (fun eq => False.elim (s.full.tight _ mem eq))
    have res := merge_blend low left right
    have := res.leaves
    have := res.ht
    have := res.work
    have := (after_ok low mask.valid ak kb).short
    have := (after_ok low mask.valid ak kb).cost
    have := trim_size k t.mask
    have := runs_pos (Rope.before k t.mask).tree
    refine ⟨⟨_,res.page,tag,?_⟩,?_,?_,?_⟩
    · rw [blend,ite_eq_left ak]
    all_goals simp only [Rope.height,runs] at * <;> omega

end Interval.Live
