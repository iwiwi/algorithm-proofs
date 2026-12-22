module

public import RangeMode.AgSifter

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def bestOf (f : Tape) (v : List Nat) (x : Nat) :=
  v.foldr (fun i j => if f i ≤ f j then j else i) x

theorem best_compete (f : Tape) (v : List Nat) : bestOf f v 0=(Sift.compete f v).val := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp only [bestOf] at *
    rw [List.foldr_cons,ih,Sift.compete]

theorem best_append (f : Tape) (v w : List Nat) (x : Nat) :
    bestOf f (v++w) x=bestOf f v (bestOf f w x) := List.foldr_append

def flat (n : Nat) (v : Rows) := (List.range n).flatMap v
def suffix (n : Nat) (v : Rows) (j : Nat) :=
  ((List.range n).drop (n-j)).flatMap v

theorem suffix_step {j n : Nat} (hj : j<n) (v : Rows) :
    suffix n v (j+1) = v (n-1-j) ++ suffix n v j := by
  unfold suffix
  have hl : n-(j+1)<(List.range n).length := by rw [List.length_range]; omega
  rw [List.drop_eq_getElem_cons hl,List.getElem_range,List.flatMap_cons,
    show n-(j+1)+1=n-j by omega,show n-(j+1)=n-1-j by omega]

theorem flat_length (n : Nat) (v : Rows) :
    (flat n v).length=total n (fun j => (v j).length) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [flat,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,total] at *; rw [ih]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {w : I → List Nat} {v : I → Rows} {c y : I → Tape} {x n t : I → Nat}

structure Contest (e : Env I) (w : I → List Nat) (t : I → Nat) : Prop where
  use : ∀ {J : Type} {g : Env J} {f : J → I} {y : J → Tape} {x : J → Nat},
    Refines e g f → Instant g y → Know g x →
    Eval g (fun i => bestOf (y i) (w (f i)) (x i)) (fun i => t (f i))

theorem Contest.pull (h : Contest e w t) (hf : Refines e g f) :
    Contest g (fun i => w (f i)) (fun i => t (f i)) :=
  ⟨fun hg => h.use (hf.trans hg)⟩

theorem Contest.congr {w' : I → List Nat} (h : Contest e w t) (hw : ∀ i, w i=w' i) :
    Contest e w' t := (funext hw : w=w') ▸ h

theorem Contest.mono {s : I → Nat} (h : Contest e w t) (ht : ∀ i, t i ≤ s i) :
    Contest e w s :=
  ⟨fun hg hy hx => (h.use hg hy hx).mono (fun _ => ht _)⟩

theorem Contest.rows (he : Room e) (hn : Know e n) (hy : Instant e y) (hx : Know e x)
    (hv : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Contest g (fun i => v (f i) (j i)) (fun i => c (f i) (j i))) :
    Eval e (fun i => bestOf (y i) (flat (n i) (v i)) (x i))
      (fun i => n i+total (n i) (c i)) := by
  let a := fun i j (_ : Nat) => bestOf (y i) (suffix (n i) (v i) j) (x i)
  let τ := fun i j => c i (n i-1-j)
  have hz : ∀ k<1, Know e (fun i => a i 0 k) := by
    intro k _
    apply hx.congr; intro i; simp [a,bestOf,suffix,List.drop_eq_nil_of_le]
  have hs : Tuple (e.iter n 1 a) 1 (fun p => a p.i (p.j+1)) (fun p => τ p.i p.j) := by
    intro k hk
    have hf := e.iter_refines n 1 a
    have hj := ((hn.sub he.one).pull hf).sub (Know.index _ _ _ _)
    have hh := hv hf hj (fun i => by have := i.lt; omega)
    apply (hh.use (Refines.refl _) (hy.pull hf) (Know.acc _ _ _ _ hk)).congr
    intro i; simp only [a,id_eq,suffix_step i.lt,best_append]
  have ht := iterate0 (s:=1) (τ:=τ) (v:=a) he hn hz hs 0 Nat.zero_lt_one
  apply (ht.mono (s:=fun i => n i+total (n i) (c i)) (fun i => by
    unfold τ; rw [Duo.total_rev]; exact Nat.le_refl _)).congr
  intro i; simp [a,suffix,flat]

theorem Contest.flat (he : Room e) (hn : Know e n)
    (hv : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Contest g (fun i => v (f i) (j i)) (fun i => c (f i) (j i))) :
    Contest e (fun i => AG.flat (n i) (v i)) (fun i => n i+total (n i) (c i)) := by
  refine ⟨?_⟩
  intro J g f y x hf hy hx
  exact Contest.rows (v:=fun i => v (f i)) (c:=fun i => c (f i))
    (he.pull hf) (hn.pull hf) hy hx (fun hg => hv (hf.trans hg))

theorem Contest.single (hx : Know e x) :
    Contest e (fun i => [x i]) (fun _ => 0) :=
  ⟨fun hf hy hk => (hy.atKey (hx.pull hf)).leIf (hy.atKey hk) hk (hx.pull hf)⟩

theorem flat_list (w : List Nat) (f : Nat → List Nat) :
    flat w.length (fun j => f (nth w j))=w.flatMap f := by
  have h : (List.range w.length).map (nth w)=w := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map,List.getElem_range,nth_in hi]
  unfold flat
  rw [←List.flatMap_map (nth w),h]

theorem flat_total (w : List Nat) (f : Nat → List Nat) :
    total w.length (fun j => (f (nth w j)).length)=(w.flatMap f).length := by
  rw [←flat_length w.length (fun j => f (nth w j)),flat_list]

theorem RandomList.contest (h : RandomList e w) (he : Room e) :
    Contest e w (fun i => (w i).length) := by
  have hc := Contest.flat (v:=fun i j => [nth (w i) j]) (c:=fun _ _ => 0)
    he h.1 (fun hf hj hi => Contest.single (h.2.get hf hj hi))
  apply (hc.mono (s:=fun i => (w i).length) (by simp [total_const])).congr
  intro i
  rw [flat_list _ (fun j => [j])]
  simp

end RangeMode.AG
