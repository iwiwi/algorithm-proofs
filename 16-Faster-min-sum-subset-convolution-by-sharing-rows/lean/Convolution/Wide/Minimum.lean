module

public import Convolution.Wide.Steps

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A linear scan of long values. Only comparisons and references are
needed. This is used when the input precision can pay for enumeration. -/

namespace MSSC.Wide

def least (l : List Int) := l.foldl min (l.headD 0)

theorem least_fold (l : List Int) (a : Int) :
    (l.foldl min a = a ∨ l.foldl min a ∈ l) ∧
    l.foldl min a ≤ a ∧ ∀ t ∈ l, l.foldl min a ≤ t := by
  induction l generalizing a with
  | nil => simp
  | cons u l ih =>
    obtain ⟨h,e,g⟩ := ih (min a u)
    rw [List.foldl_cons]
    refine ⟨?_,Int.le_trans e (Int.min_le_left ..),?_⟩
    · rcases h with h|h
      · rw [h,Int.min_def]; split <;> simp
      · exact .inr (List.mem_cons_of_mem _ h)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact Int.le_trans e (Int.min_le_right ..)
      · exact g t ht

theorem head_member {l : List Int} (hl : 0 < l.length) : l.headD 0 ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => exact List.mem_cons_self ..

theorem least_spec {l : List Int} (hl : 0 < l.length) :
    least l ∈ l ∧ ∀ t ∈ l, least l ≤ t := by
  obtain ⟨h,_,g⟩ := least_fold l (l.headD 0)
  unfold least
  exact ⟨h.elim (fun e => e.symm ▸ head_member hl) id,g⟩

variable {A I : Type} [Model A] {n b k t : I → Nat} {l : I → List Int} {x : I → A}

def scan (h : Work n x l t)
    (hl : Small n (fun i => (l i).length))
    (hp : ∀ i, 0 < (l i).length) (hb : ∀ i u, u ∈ l i → u.natAbs ≤ 2^b i)
    (hw : Within n b k)
    (hc : Within n (fun i => (l i).length) t)
    (ht : Within n (fun i => (l i).length*k i) t) :
    Work n x (fun i => least (l i)) t := by
  let r i := (l i).length
  let a i := (l i).headD 0
  let s i j := ((l i).drop j, ((l i).take j).foldl min (a i))
  have hm (i j) : (s i j).2 ∈ l i := by
    change ((l i).take j).foldl min (a i) ∈ l i
    rcases (least_fold ((l i).take j) (a i)).1 with e|e
    · exact e.symm ▸ head_member (hp i)
    · exact List.mem_of_mem_take e
  have hr : Work n x r t :=
    h.thenDo ((Work.length _).budget (hc.add ((Poly.const 1).within _)))
  have ha : Work n x a t :=
    (h.both ((Fast.lit _ 0).work _)).finish (Work.head _ _)
  have h0 : Work n x (fun i => s i 0) t := (h.both ha).change fun _ => by simp [s]
  let u (p : Tick r) := (l p.1)[p.2.val]'p.2.isLt
  have he (p : Tick r) : (l p.1).drop p.2.val = u p :: (l p.1).drop (p.2.val+1) :=
    List.drop_eq_getElem_cons p.2.isLt
  let X (p : Tick r) := (x p.1,p.2.val,s p.1 p.2.val)
  let N (p : Tick r) := n p.1
  have g := (Fast.id (n := N) X).snd.snd
  have hu : Fast N X u := (g.fst.head g.snd).change (fun p => by simp [X,s,he p])
  have hv := linear .min (fun _ _ => rfl) g.snd hu
    (bit_cost (fun p => hb p.1 _ (hm _ _)) (hw.reindex Sigma.fst))
    (bit_cost (fun p => hb p.1 _ (List.getElem_mem p.2.isLt)) (hw.reindex Sigma.fst))
  have h' : Work N X (fun p => s p.1 (p.2.val+1)) (fun p => k p.1) := by
    apply ((g.fst.tail.work _).both hv).change
    intro p
    simp only [X,s,he p,List.tail_cons,List.take_succ_eq_append_getElem p.2.isLt,
      List.foldl_append,List.foldl_cons,List.foldl_nil,u]
  exact (steps s hr hl h0 h' hc ht).finish ((Fast.id _).snd.change fun _ =>
    by simp [s,r,least,a])

end MSSC.Wide
