module

public import Convolution.Masks

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n d m : I → Nat} {x : I → A} {a b : I → Mask} {xs : I → List B}

def Known.filter [Sized B] {f : I → B → Bool} (h : Known n x xs)
    (hf : Fast (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val)) : Known n x (fun i => (xs i).filter (f i)) := by
  have h' := (Batch.fast h.fast).filter (f := f) hf
  exact (h'.code.fast h.small.length).see (Small.list
    (h.small.length.mono fun _ => List.length_filter_le _ _)
    (ShortRows.filter h.small.items _))

def Known.pop (h : Known n x a) : Known n x (fun i => MSSC.pop (a i)) :=
  (h.filter (f := fun _ => id) (Fast.id _).snd).length

def Known.cup (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => MSSC.cup (a i) (b i)) := by
  have z := ha.zip hb (Known.bool _ false).bool (Known.bool _ false).bool
  apply (z.map (f := fun _ y => (y.1 || y.2))
    ((Fast.id _).snd.fst.or (Fast.id _).snd.snd).bool).change
  intro i
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [MSSC.cup]

def Known.bit (x : I → A) (c : Bool) : Known n x (fun _ => c) :=
  (Known.bool _ c).bool

def Known.color {v : I → Pair} (hv : Known n x v) (c e : Bool) :
    Known n x (fun i => MSSC.color c e (v i)) :=
  ((bit _ c).cons hv.fst).pair ((bit _ e).cons hv.snd)

def Fast.cube (hd : Fast n x d) (pd : Poly n d) :
    Batch n x (fun i => MSSC.cube (d i)) (fun i => 2^d i) :=
  Batch.draws ((Known.bool _ false).cons ((Known.bool _ true).cons (Fast.nil _ _)))
    hd pd fun _ => by decide

theorem ShortRows.cube (pd : Poly n d) :
    ShortRows n (fun i => MSSC.cube (d i)) :=
  Small.bools ((pd.reindex Sigma.fst).mono fun p => Nat.le_of_eq (mem_cube.mp p.2.property))

theorem ShortRows.splits (pa : Small n a) :
    ShortRows n (fun i => MSSC.splits (a i)) := by
  let l i := MSSC.splits (a i)
  have h := pa.length.reindex (Sigma.fst (β := fun i => {u // u ∈ l i}))
  exact Small.pair
    (Small.bools (h.mono fun p => Nat.le_of_eq (cut_of_mem p.2.property).len.1))
    (Small.bools (h.mono fun p => Nat.le_of_eq (cut_of_mem p.2.property).len.2))

theorem ShortRows.rows (pd : Poly n d) :
    ShortRows n (fun i => MSSC.rows (d i)) :=
  Small.pair
    (Small.bools ((pd.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (row_lengths p.2.property).1))
    (Small.bools ((pd.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (row_lengths p.2.property).2))

theorem pop_drop (s : Mask) (j : Nat) : pop (s.drop j) ≤ pop s := by
  have h := pop_append (s.take j) (s.drop j)
  rw [List.take_append_drop] at h
  omega

def Known.splits (ha : Known n x a) :
    Batch n x (fun i => MSSC.splits (a i)) (fun i => 2^MSSC.pop (a i)) := by
  let r i := (a i).length
  let y i j := (a i).drop (r i-j)
  let s i j := MSSC.splits (y i j)
  let t i := 2^MSSC.pop (a i)
  let X := fun p : Tick r => (x p.1,p.2.val,s p.1 p.2.val)
  let N := fun p : Tick r => n p.1
  have pr := ha.small.length
  have hr := ha.length
  have h0 : Work n x (fun i => s i 0) t := by
    have q := (Fast.nil (n := n) x Bool).pair (Fast.nil x Bool)
    exact ((q.cons (Fast.nil _ _)).work _).change fun i => by simp [s,y,r,MSSC.splits]
  have hj : Known N X (fun p => p.2.val) := (Fast.id _).snd.fst.nat pr.tick
  have hv := (hr.tick r s).sub hj
  have hw := hv.sub (.nat _ 1)
  have pl : Poly N (fun p => r p.1 - p.2.val) :=
    (pr.reindex Sigma.fst).mono (fun _ => Nat.sub_le _ _)
  have hl : Known N X (fun p => y p.1 p.2.val) :=
    (ha.tick r s).drop hv.fast pl
  have hb := (ha.tick r s).nth hw.fast (pl.mono fun _ => Nat.sub_le _ _) (.bit _ false)
  have he : ∀ p : Tick r, y p.1 (p.2.val+1) =
      (a p.1).getD (r p.1-p.2.val-1) false :: y p.1 p.2.val := by
    intro p
    have lt := p.2.isLt
    have lm : r p.1-p.2.val-1 < (a p.1).length := by change _ < r p.1; omega
    unfold y
    rw [show r p.1 - (p.2.val+1) = r p.1-p.2.val-1 by omega,List.drop_eq_getElem_cons lm,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lm]
    simp only [Option.getD_some,show r p.1-p.2.val-1+1 = r p.1-p.2.val by omega]
  have h : Batch N X (fun p => s p.1 p.2.val) (fun p => t p.1) :=
    ⟨(Fast.id _).snd.snd.work _,.by_le fun p => by
      simp only [s,y,t,length_splits]
      exact Nat.pow_le_pow_right (by decide) (pop_drop ..)⟩
  have hm (c e : Bool) := h.map (f := fun _ => MSSC.color c e)
    (((ShortRows.splits hl.small).arg X).color c e).fast
  have h' := hb.fast.cond ((hm true false).append (hm false true)).code (hm false false).code
  have hs : Work N X (fun p => s p.1 (p.2.val+1)) (fun p => t p.1) := by
    apply h'.change
    intro p
    unfold s
    rw [he]
    cases (a p.1).getD (r p.1 - p.2.val - 1) false <;> rfl
  refine ⟨(Work.iterate s hr.fast pr h0 hs).change ?_, .by_le fun _ => by simp⟩
  intro i; simp [s,y,r]

def Fast.rows (hd : Fast n x d) (pd : Poly n d) :
    Batch n x (fun i => MSSC.rows (d i)) (fun i => 3^d i) := by
  have h := (hd.cube pd).grow (b := fun i => 3^d i)
    (.by_le fun _ => Nat.pow_le_pow_left (by decide) _)
  apply h.flat (f := fun _ => splits) (w := fun _ u => 2^pop u)
    ((ShortRows.cube pd).arg x).splits
  exact .by_le fun _ => by rw [cube_power]; exact Nat.le_refl _

abbrev Point := Mask × Nat
def grid (d m : Nat) := cross (cube d) (List.range m)

@[simp] theorem mem_grid {d m : Nat} {p : Point} :
    p ∈ grid d m ↔ p.1.length = d ∧ p.2 < m := by
  cases p
  simp [grid]

@[simp] theorem length_grid (d m : Nat) : (grid d m).length = 2^d * m := by simp [grid]

theorem nodup_grid (d m : Nat) : (grid d m).Nodup :=
  nodup_cross (nodup_cube _) List.nodup_range

theorem ShortRows.grid (pd : Poly n d) (hm : Small n m) :
    ShortRows n (fun i => MSSC.grid (d i) (m i)) :=
  (ShortRows.cube pd).cross (ShortRows.range hm)

def Fast.grid (hd : Fast n x d) (pd : Poly n d) (hm : Known n x m)
    (pos : ∀ i, 0 < m i) :
    Batch n x (fun i => MSSC.grid (d i) (m i)) (fun i => 2^d i * m i) :=
  ((hd.cube pd).grow (.by_le fun i => Nat.le_mul_of_pos_right _ (pos i))).cross
    ((Batch.range hm).grow (.by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
    (.by_le fun _ => by simp)

end MSSC
