module

public import Convolution.Reserve.Direct

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! A whole equality pass, including all rank classes and both orders. -/

namespace MSSC.Reserve

theorem length_directed {q : Query} {j : Nat} {s : Mask} (h : s ∈ directed q j) :
    s.length=q.n := by
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  rcases pieces_mem.mp h with g|⟨p,g⟩
  · unfold quick at g
    split at g
    · exact (mem_cube.mp (List.mem_filter.mp g).1).trans (q.profile_dim _)
    · nomatch g
  · unfold batch at g
    split at g
    · obtain ⟨w,_,hm⟩ := List.mem_flatMap.mp g
      exact (mem_emit.mp hm).1
    · nomatch g

variable {I A : Type} [Model A] {n j : I → Nat} {x : I → A} {q : I → Query} {r : I → Profile}

def jobWork (p : Pattern) (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (hr : Planned n x r) (he : ∀ i, (r i).n=(q i).n)
    (hw : ∀ i, winning p (r i).a (r i).b (r i).c) (hj : Known n x j) :
    let t i := p.dims (r i).n
    let l i := share (r i).n (j i) (jobs (r i) (t i))
    ScheduledList n (fun i => gear (r i).n) x (fun i => (l i).flatMap (emit (q i) (t i))) (fun i => 2^(r i).n) := by
  let t i := p.dims (r i).n
  let l i := share (r i).n (j i) (jobs (r i) (t i))
  obtain ⟨g,s⟩ := jobList p hr hw
  have sh := short_share s (fun i => (r i).n) j
  have a := shareWork g hr.N.pow2.small hr.N hj
  have hl : Poly n (fun i => (l i).length) :=
    ((poly_loss hr.N.poly).add (.const 1)).mono fun i => small_share (jobs_count (hw i)) (j i)
  have legal' (z : AtList l) : Legal (q z.1).n (t z.1) z.2.val := by
    rw [← he]
    exact legal (outer_pos (hw z.1)) (subset z.2.property)
  have cost (i : I) : (t i).endRoom ≤ 8*2^(q i).n := by
    rw [← he];exact p.price_bound _
  have e := emitWork (h.member l) (fun z => hq z.1) ((p.shape hr.N).member l)
    (sh.arg x) legal' (fun z => cost z.1)
  exact (a.schedule (fun i => gear (r i).n)).flatPoly (f := fun i => emit (q i) (t i)) hl
    ((e.relax (fun z => p.gear_bound (r z.1).n)).grow (.by_le fun z => by rw [he];exact Nat.le_refl _))

def batchWork (p : Pattern) (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (hr : Planned n x r) (he : ∀ i, (r i).n=(q i).n) (hj : Known n x j) :
    ScheduledList n (fun i => gear (r i).n) x (fun i => batch p (q i) (r i) (j i)) (fun i => 2^(r i).n) := by
  let f := Subtype.val (p := fun i => winning p (r i).a (r i).b (r i).c)
  apply gate (P := fun i => winning p (r i).a (r i).b (r i).c) (winTest p hr)
  exact jobWork p (h.pull f) (fun z => hq (f z)) (hr.pull f) (fun z => he (f z))
    (fun z => z.property) (hj.pull f)

def piecesWork (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (hr : Planned n x r) (he : ∀ i, (r i).n=(q i).n) (hj : Known n x j) :
    ScheduledList n (fun i => gear (q i).n) x (fun i => pieces (q i) (r i) (j i)) (fun i => 2^(q i).n) := by
  let g (p : Pattern) := batchWork p h hq hr he hj
  have t := (((quickWork h hr hj).append (g .central)).append (g .adjacent)).append (g .middle)
  have u := ((t.append (g .near)).append (g .upper)).append (g .high)
  have a := (((u.append (g .higher)).append (g .last)).append (g .low)).append (g .rare)
  exact (a.relax (fun i => by rw [he];exact Nat.le_refl _)).grow
    (.by_le fun i => by rw [he]; exact Nat.le_refl _)

def directedWork (h : TablesIn n x q) (hq : ∀ i, (q i).bounded) (hj : Known n x j) :
    ScheduledList n (fun i => gear (q i).n) x (fun i => directed (q i) (j i)) (fun i => 2^(q i).n) := by
  let l i := (q i).ranks
  let f i w := pieces (q i) ((q i).profile w) (j i)
  have hd := h.N.add (.const _ 1)
  have hl : Poly n (fun i => (l i).length) := by
    simp only [l,Query.ranks,length_cross,List.length_range]
    exact hd.poly.mul hd.poly
  let N (p : AtList l) := n p.1
  let X (p : AtList l) := (x p.1,p.2.val)
  have hu : Param N X (fun p => p.2.val.1) :=
    ⟨(Fast.id _).snd.fst,(h.N.poly.reindex Sigma.fst).mono fun p =>
      Nat.le_of_lt_succ (List.mem_range.mp (mem_cross.mp p.2.property).1)⟩
  have hv : Param N X (fun p => p.2.val.2) :=
    ⟨(Fast.id _).snd.snd,(h.N.poly.reindex Sigma.fst).mono fun p =>
      Nat.le_of_lt_succ (List.mem_range.mp (mem_cross.mp p.2.property).2)⟩
  have hn := h.N.member l
  have b := hv.minimum hn
  have a := hu.minimum (b.minimum (hn.sub b))
  have ht : Planned N X (fun p => (q p.1).profile p.2.val) := ⟨a,b,hn.sub (a.add b)⟩
  have e := piecesWork (h.member l) (fun z => hq z.1) ht (fun _ => Query.profile_dim ..) (hj.member l)
  have u := (Batch.range hd.known).grow (b := fun i => 2^(q i).n) (hd.poly.within _)
  have hp : Batch n x l (fun i => 2^(q i).n) := u.cross u (by
    simp only [List.length_range]; exact (hd.poly.mul hd.poly).within _)
  exact (hp.schedule _).flatPoly (f := f) hl e

def flagsWork (h : TablesIn n x q) (hq : ∀ i, (q i).bounded) (hj : Known n x j) :
    let v i := flags (q i) (j i)
    Certified (Act n (fun i => gear (q i).n) x v (fun i => 2^(q i).n)) (ShortTable n v) := by
  let l i := hits (q i) (j i)
  have ha : TablesIn n x (fun i => (q i).swap) := ⟨h.N,h.b,h.Y,h.X,h.Z⟩
  have hb : ∀ i, (q i).swap.bounded :=
    fun i s => ⟨(hq i s).2.1,(hq i s).1,(hq i s).2.2⟩
  have g := (directedWork h hq hj).append (directedWork (q := fun i => (q i).swap) ha hb hj)
  have s : ShortRows n l := by
    apply Small.bools
    apply (h.N.poly.reindex Sigma.fst).mono
    intro z
    apply Nat.le_of_eq
    rcases List.mem_append.mp z.2.property with hu|hu
    · exact length_directed (q := q z.1) (j := j z.1) hu
    · exact length_directed (q := (q z.1).swap) (j := j z.1) hu
  have hv := (s.arg x).pair (.int _ 1)
  exact (g.map (f := fun _ s => (s,(1:Int))) hv.fast).scatterPair (.image hv.small) h.N.pow2.small

end MSSC.Reserve
