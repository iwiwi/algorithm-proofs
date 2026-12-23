module

public import Convolution.SumTables

@[expose] public section
set_option autoImplicit false

/-! Explicit minimization on a generated list. The scan carries a tail
pointer and a best record. Scores are computed once before the scan. -/

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C] {n b d r : I → Nat} {x : I → A}

def better (u v : B × Nat) : B × Nat := if u.2 ≤ v.2 then u else v

def cheapest (l : List (B × Nat)) (v : B × Nat) := l.foldl better (l.headD v)

def select (l : List B) (v : B) (f : B → Nat) :=
  (cheapest (l.map fun u => (u,f u)) (v,0)).1

omit [Model B] in
theorem fold_best (l : List (B × Nat)) (v : B × Nat) :
    (l.foldl better v = v ∨ l.foldl better v ∈ l) ∧
    (l.foldl better v).2 ≤ v.2 ∧ ∀ u ∈ l, (l.foldl better v).2 ≤ u.2 := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,g,e⟩ := ih (better v a)
    rw [List.foldl_cons]
    refine ⟨?_,?_,?_⟩
    · rcases h with h|h
      · rw [h]; unfold better; split <;> simp
      · exact .inr (List.mem_cons_of_mem _ h)
    · exact Nat.le_trans g (by unfold better; split <;> omega)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Nat.le_trans g (by unfold better; split <;> omega)
      · exact e u hu

omit [Model B] in
theorem select_spec {l : List B} (hl : 0 < l.length) (v : B) (f : B → Nat) :
    select l v f ∈ l ∧ ∀ u ∈ l, f (select l v f) ≤ f u := by
  let w := l.map fun a => (a,f a)
  let a := w.headD (v,0)
  have ha : a ∈ w := by
    have h : 0 < w.length := by simpa [w]
    cases he : w with
    | nil => simp [he] at h
    | cons u l => simp [a,he]
  obtain ⟨h,_,e⟩ := fold_best w a
  have h' : w.foldl better a ∈ w := h.elim (fun eq => eq.symm ▸ ha) id
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp h'
  change (w.foldl better a).1 ∈ l ∧ _
  refine ⟨by rw [← eq]; exact hz,?_⟩
  intro u hu
  have he := e (u,f u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  change f (w.foldl better a).1 ≤ _
  rw [← eq] at he ⊢
  exact he

omit [Model B] in
theorem select_mean {l : List B} (v : B) (f : B → Nat) :
    l.length * f (select l v f) ≤ mass l f := by
  by_cases hl : 0 < l.length
  · rw [← mass_const]
    exact mass_le (select_spec hl v f).2
  · simp [show l = [] from List.length_eq_zero_iff.mp (by omega)]

def Work.scan (s : I → Nat → B) (hr : Work n x r b) (hp : Small n r)
    (hc : Within n r b) (h0 : Work n x (fun i => s i 0) b)
    (h : Fast (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
      (fun p => s p.1 (p.2.val+1))) :
    Work n x (fun i => s i (r i)) b := by
  apply ((Work.id x).kpair (hr.both h0) ((Poly.const 1).within _) (.refl _ _)).thenDo
  apply (Work.loop (s := s) (t := fun _ _ => 1) h).budget
  apply (hc.factor ((Poly.const 1).add hp.bits_nat)).mono
  intro i
  exact Nat.le_trans (mass_bound fun j hj =>
    Nat.add_le_add_left (bits_mono (Nat.le_of_lt (List.mem_range.mp hj))) 1)
    (by simp)

def Batch.cheapest [Sized B] {l : I → List (B × Nat)} {v : I → B × Nat}
    (h : Batch n x l b) (hs : ShortRows n l) (hb : Small n b) (hv : Known n x v) :
    Work n x (fun i => MSSC.cheapest (l i) (v i)) b := by
  let r i := (l i).length
  let a i := (l i).headD (v i)
  let s i j := ((l i).drop j, ((l i).take j).foldl better (a i))
  have hr : Work n x r b :=
    h.code.thenDo ((Work.length _).budget (h.count.add ((Poly.const 1).within _)))
  have ha : Work n x a b := (h.code.both (hv.fast.work _)).finish (Work.head _ _)
  have h0 : Work n x (fun i => s i 0) b :=
    (h.code.both ha).change (fun i => by simp [s])
  have st : Small (fun p : Tick r => n p.1) (fun p => (s p.1 p.2.val).2) := by
    obtain ⟨e,he⟩ := hs
    apply (((((Poly.base n).add (.const 2)).pow e).add hv.small).reindex Sigma.fst).mono
    intro p
    have hv' : Sized.size (a p.1) ≤ (n p.1+2)^e + Sized.size (v p.1) := by
      cases eq : l p.1 with
      | nil => simp [a,eq,List.headD]
      | cons u t =>
        have hw := he ⟨p.1,u,by simp [eq]⟩
        simp only [a,eq,List.headD]
        exact Nat.le_trans hw (Nat.le_add_right _ _)
    rcases (fold_best ((l p.1).take p.2.val) (a p.1)).1 with eq|hm
    · simpa only [s,eq,Function.comp_apply] using hv'
    · exact Nat.le_trans (he ⟨p.1,_,List.mem_of_mem_take hm⟩) (Nat.le_add_right _ _)
  let u (p : Tick r) := (l p.1)[p.2.val]'p.2.isLt
  have he (p : Tick r) : (l p.1).drop p.2.val = u p :: (l p.1).drop (p.2.val+1) :=
    List.drop_eq_getElem_cons p.2.isLt
  have se : Small (fun p : Tick r => n p.1) u :=
    Small.reindex hs (fun p : Tick r => ⟨p.1,u p,List.getElem_mem p.2.isLt⟩)
  let X := fun p : Tick r => (x p.1,p.2.val,s p.1 p.2.val)
  let N := fun p : Tick r => n p.1
  have g := (Fast.id (n := N) X).snd.snd
  have ha' := g.snd.see st
  have hu : Known N X u :=
    ((g.fst.head g.snd).change (fun p => by simp [X,s, he p])).see se
  have h' : Fast N X (fun p => s p.1 (p.2.val+1)) := by
    apply (g.fst.tail.pair ((ha'.snd.le hu.snd).choose g.snd hu.fast)).change
    intro p
    simp only [X,s, he p,List.tail_cons,List.take_succ_eq_append_getElem p.2.isLt,
      List.foldl_append,List.foldl_cons,List.foldl_nil,better,u]
    simp
  apply (Work.scan s hr (Small.ofWithin h.count hb) h.count h0 h').finish
  exact (Fast.id _).snd.change fun _ => by simp [s,r,MSSC.cheapest,a]

end MSSC
