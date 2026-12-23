module

public import Convolution.Reserve.Traces

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

variable {I A : Type} [Model A] {n j : I → Nat} {x : I → A} {r : I → Profile}
    {q : I → Query} {u : I → Triple}

structure Seen (n : I → Nat) (x : I → A) (u : I → Triple) where
  a : Param n x (fun i => (u i).1)
  b : Param n x (fun i => (u i).2.1)
  c : Param n x (fun i => (u i).2.2)

def seen (h : Planned n x r) (hu : Fast n x u) (hv : ∀ i, u i ∈ triples (r i).n) :
    Seen n x u :=
  ⟨⟨hu.fst,h.N.poly.mono fun i => (triples_mem.mp (hv i)).1⟩,
   ⟨hu.snd.fst,h.N.poly.mono fun i => (triples_mem.mp (hv i)).2.1⟩,
   ⟨hu.snd.snd,h.N.poly.mono fun i => (triples_mem.mp (hv i)).2.2⟩⟩

def halfTest (h : Planned n x r) (t : Seen n x u) :
    Fast n x (fun i => fitsHalf (r i) (u i)) :=
  (((t.a.known.le h.a.known).and (t.b.known.le h.b.known)).and (t.c.known.le h.c.known)).and
    (((t.a.add t.b).add t.c).known.eq (h.N.div 2).known)

def halvesWork (h : Planned n x r) :
    Batch n x (fun i => halves (r i)) (fun i => 2^(r i).n) :=
  (h.N.triples _).filter (f := fun i => fitsHalf (r i))
    (halfTest (h.member _) (seen (h.member _) (Fast.id _).snd (fun z => z.2.property)))

def matched (h : TablesIn n x q) {u : I → Pair} (hu : Known n x u) :
    Fast n x (fun i => matchesSum (q i) (u i)) :=
  ((h.X.read hu.fst).iadd (h.Y.read hu.snd)).eq (h.Z.read (hu.fst.cup hu.snd))

/- Each left record reads the entire second list by reference. We
insert a zero for a failed test, so extraction can scan just the cube. -/
def castVote (h : TablesIn n x q) {y : I → Pair} (hy : Known n x y) :
    Known n x (fun i => vote (q i) (y i)) :=
  (hy.fst.cup hy.snd).pair (Known.choose (matched h hy) (.int _ 1) (.int _ 0))

def joinWork (g : TablesIn n x q) (h : Planned n x r) (hl : ∀ i, light (r i)) (hj : Known n x j)
    (t : Seen n x u) (hv : ∀ i, u i ∈ halves (r i)) :
    Feeds n x (fun i => (joined (r i) (j i) (u i)).map (vote (q i)))
      (fun i => passWork (r i).n) (fun i => 2^(r i).n) := by
  let m i := (r i).n
  let l i := share (m i) (j i) (firstRows (u i))
  let y i := lastRows (r i) (u i)
  obtain ⟨a,sa⟩ := colorsWork (m := m) t.a t.b t.c 1 (fun i => (lengths (hv i)).1)
  obtain ⟨b,sb⟩ := colorsWork (m := m) (h.a.sub t.a) (h.b.sub t.b) (h.c.sub t.c) 1
    (fun i => (lengths (hv i)).2)
  have hd := shareWork a h.N.pow2.small h.N hj
  let f i v := (y i).map fun z => vote (q i) (together (v,z))
  let B i := passWork (r i).n
  let N (z : AtList l) := n z.1
  let X (z : AtList l) := ((x z.1,y z.1),z.2.val)
  let ys (z : AtList l) := y z.1
  have hx : Fast N X ys := (Fast.id _).fst.snd
  have hy := ((short_share sa m j).arg (fun i => (x i,y i))).member ys
  have hz := (sb.pull (fun z : AtList l => z.1)).arg X
  have hr := (hy.fst.append hz.fst).pair (hy.snd.append hz.snd)
  have ga : TablesIn n (fun i => (x i,y i)) q :=
    ⟨g.N.attach _,g.b.attach _,g.X.attach _,g.Y.attach _,g.Z.attach _⟩
  have he := castVote ((ga.member l).member ys) hr
  have hf := (Batch.fast hx).map (f := fun z a => vote (q z.1) (together (z.2.val,a))) he.fast
  have hw : Within n (fun i => 2^(r i).n) B := .by_le fun _ => work_min _
  refine Feeds.prep b.code.keep ?_ hw (.refl _ _)
  have hb := Feeds.flat (xs := l) (f := f) (w := fun i _ => (y i).length) (b := B)
    (s := fun i => 2^(r i).n) (hd.attach y)
    ((Feeds.send hf).budget (.refl _ _) (b.count.reindex Sigma.fst)) hw (.refl _ _)
    (.ofFactor (.const 3) fun i => by
      rw [mass_const]
      exact Nat.le_trans (joined_length (hl i) (hv i) (j i)) (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  exact hb.change fun i => by simp [f,joined,cross,List.map_flatMap,l,m,y,Function.comp_def]

def directWork (g : TablesIn n x q) (h : Planned n x r) (hl : ∀ i, light (r i)) (hj : Known n x j) :
    Feeds n x (fun i => (direct (r i) (j i)).map (vote (q i)))
      (fun i => passWork (r i).n) (fun i => 2^(r i).n) := by
  let v i := halves (r i)
  have hh := h.member v
  have hu := seen (u := fun z : AtList v => z.2.val) hh (Fast.id _).snd
    (fun z => (List.mem_filter.mp z.2.property).1)
  have p := h.N.poly.add (.const 1)
  have e : Poly n (fun i => (v i).length) := by
    apply (p.mul (p.mul p)).mono
    intro i
    apply Nat.le_trans (List.length_filter_le ..)
    simp only [triples,length_cross,List.length_range,Nat.le_refl]
  have he := joinWork (g.member v) hh (fun z => hl z.1) (hj.member v) hu (fun z => z.2.property)
  let f i z := (joined (r i) (j i) z).map (vote (q i))
  have hb := Feeds.flat (xs := v) (f := f) (w := fun i _ => passWork (r i).n)
    (b := fun i => passWork (r i).n) (s := fun i => 2^(r i).n)
    (halvesWork h) he (.by_le fun _ => work_min _) (.refl _ _)
    (.ofFactor e fun _ => by rw [mass_const];exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact hb.change fun i => by simp [direct,List.map_flatMap,f,v]

def quickWork (h : TablesIn n x q) (hr : Planned n x r) (hj : Known n x j) :
    ScheduledList n (fun i => gear (r i).n) x
      (fun i => quick (q i) (r i) (j i)) (fun i => 2^(r i).n) := by
  apply gate (P := fun i => light (r i)) (lightTest hr)
  let f := Subtype.val (p := fun i => light (r i))
  let m i := (r (f i)).n
  let y i := votes (q (f i)) (r (f i)) (j (f i))
  let l i := (direct (r (f i)) (j (f i))).map (vote (q (f i)))
  have hp := hr.pull f
  have g := directWork (h.pull f) hp (fun z => z.property) (hj.pull f)
  have hs : ShortRows (fun i => n (f i)) l := by
    apply Small.pair
    · apply Small.bools
      apply (hp.N.poly.reindex Sigma.fst).mono
      rintro ⟨i,z,hz⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      exact Nat.le_of_eq (length_direct hu)
    · apply (Poly.const (bits 1)).mono
      rintro ⟨i,z,hz⟩
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      simp only [vote]
      split <;> decide
  have hb := (workKnown hp.N).small
  have ht : ShortTable (fun i => n (f i)) y := .scatter (Small.ofWithin g.count hb) hs
  have hv := g.scatter (v := fun i => gear (m i)) hs hb (.refl _ _) (fun i => cube (m i))
    (.by_le fun _ => Nat.le_of_eq (length_cube _)) (by
      intro i z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      exact mem_cube.mpr (length_direct hu))
  let X i := (x (f i),y i)
  let d i := cube (m i)
  have hk := (ShortRows.cube hp.N.poly).arg X
  have hr := ((Fast.id (n := fun i => n (f i)) X).snd.member d).read (ht.pull Sigma.fst) hk
  exact ScheduledList.bind hv.keep (((hp.N.fast.cube hp.N.poly).attach y).filter
    (f := fun i s => !(decide (y i s=0))) (hr.eq (.int _ 0)).not)

end MSSC.Reserve
