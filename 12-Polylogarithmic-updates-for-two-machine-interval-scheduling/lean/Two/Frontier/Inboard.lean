module
public import Two.Frontier.OpenBench

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Cell

variable {I : Type} {D : Context I} {m : I → Nat} {P : I → Int}
  {b : I → Bool} {s t : I → Station} {q : I → Toll}
  {x y w z : I → Keys}

def exposeBatch (p : Period δ D P) (v : SetRead δ D w)
    (j : ∀ i, z i=(w i).union (y i))
    (o : SetRead δ D x) (a : Batch δ D m (fun i => (y i).diff (x i)))
    (h : Test δ D (fun i => b i=true))
    (g : ∀ i, Grows (P i) ⟨x i,y i⟩)
    (old : ∀ i, b i=true → ∀ k ∈ x i, k ∈ w i) (tiny : ∀ i, b i=false → (x i).size ≤ 20) :
    Batch δ D m (fun i => (z i).diff (w i)) := by
  have c := coldBatch p h o (fun _ => (g _).1) tiny a.pos
  apply Batch.retain (a.union c) v
  intro i k
  have := old i
  have := (g i).2.2 k
  simp only [j,mem_union,mem_diff,coldKeys]
  split <;> simp_all <;> grind

def ActiveBench.shown (v : ActiveBench δ D m P b s t q) :
    BookBatch δ D m (fun i => BookDelta (pairOf (s i) (t i) (fun z => z.marks.pure))) := by
  have old : Fast δ D (fun i => catalog (s i).marks.pure) := v.full.left.left.right.right
  have raw : Fast δ D (fun i => catalog (s i).raw.pure) := v.full.right.right.right.right.left
  have z (i : I) : (t i).marks=(s i).marks.mix (Site.reveal (b i) (t i).site.base) := by
    obtain ⟨_,_,_,w⟩ := (v.done i).renew
    rw [Station.marks,w]; rfl
  have h (i : I) := (v.done i).start.own
  have y (i : I) := (v.done i).raised (v.per.pos i)
  have coldAt (i : I) (e : (s i).site.mature=false) := (h i).cold e
  have k (i : I) (e : (s i).site.mature=true) := ((h i).hot e).2
  have l (i : I) : (t i).marks.fronts = ((s i).marks.fronts.union
      (t i).raw.fronts).union (t i).active := by
    rw [z]
    ext
    simp only [Marks.mix,Site.reveal,Station.raw,Station.active,mem_union]; grind
  have new : Batch δ D m (fun i => (t i).marks.fronts.diff (s i).marks.fronts) := by
    have ra := coldBatch v.per v.green (x:=fun i => (s i).raw.fronts) (unpack raw).1
      (fun i => (h i).base.inside.1) (by
        intro i e
        have := (coldAt i e).2.1
        unfold Marks.total at this
        unfold Station.raw; omega) v.pos
    have ab := coldBatch v.per v.green (x:=fun i => (s i).active)
      v.full.right.right.right.left (fun i => (h i).base.active)
      (fun i e => Nat.le_trans (coldAt i e).1 (by decide)) v.pos
    apply Batch.retain (((v.raw.base.union v.added).union ra).union ab) (unpack old).1
    intro i x
    have g : x ∈ (s i).raw.fronts → x ∈ (t i).raw.fronts := (y i).seen.1.2.2 x
    have c : x ∈ (s i).active → x ∈ (t i).active := (y i).carried _
    have r (a : (s i).site.mature=true) : x ∈ (s i).raw.fronts ∨ x ∈ (s i).active →
        x ∈ (s i).marks.fronts := fun f => (k i a).1 _ ((mem_union ..).mpr f)
    simp only [pairOf,BookDelta,Marks.pure,l,coldKeys,mem_union,mem_diff]
    split <;> grind [not_mem]
  refine ⟨new,?_,?_⟩
  · exact exposeBatch v.per (w:=fun i => (s i).marks.high) (z:=fun i => (t i).marks.high)
      (unpack old).2.1 (fun i => by rw [z]; rfl) (unpack raw).2.1 v.raw.mid v.green
      (fun i => (y i).seen.2.1) (fun i e => (k i e).2.1)
      (by intro i e; have := (coldAt i e).2.1; simp only [Marks.total] at this
          change (s i).site.base.seen.high.size ≤ 20; omega)
  · have cold := coldBatch v.per v.green (x:=fun i => (s i).raw.middle)
      (unpack raw).2.2 (fun i => (h i).base.inside.2.2)
      (by intro i e; have := (coldAt i e).2.1; simp only [Marks.total] at this
          change (s i).site.base.seen.middle.size ≤ 20; omega) v.pos
    have tags (i : I) (x : Int) :
        x ∈ (t i).marks.middle.diff (s i).marks.middle ↔
        ¬b i=true ∧ x ∉ (s i).marks.middle ∧ x ∈ (t i).raw.middle := by
      rw [z]
      simp only [Station.raw,Marks.mix,Site.reveal,mem_diff,mem_union]
      split <;> grind [not_mem]
    change Batch _ _ _ (fun i => (t i).marks.middle.diff (s i).marks.middle)
    apply (v.raw.side.union cold).select
    · intro i x m
      obtain ⟨d,x₁,x₂⟩ := (tags i x).mp m
      have r (a : (s i).site.mature=true) : x ∉ (s i).raw.middle := by
        have f := (k i a).2.2 x
        simp only [Site.reveal,ite_eq_right d] at f
        exact fun g => x₁ (f g)
      change x ∈ ((t i).raw.middle.diff (s i).raw.middle).union
        (coldKeys (s i).site.mature (s i).raw.middle)
      simp only [coldKeys,mem_union,mem_diff]
      split <;> grind
    · intro J E e r x m w
      refine ((v.test.atCtx r).neg.and
        ((Stored.atCtx (unpack old).2.2 r).member w).neg).iff ?_
      intro j
      rw [tags]
      have sub : x j ∈ (s (e j)).raw.middle → x j ∈ (t (e j)).raw.middle :=
        (y _).seen.2.2.2.2 _
      have a : x j ∈ ((t (e j)).raw.middle.diff (s (e j)).raw.middle).union
          (coldKeys (s (e j)).site.mature (s (e j)).raw.middle) := m j
      simp only [mem_union,mem_diff,coldKeys] at a
      have u : x j ∈ (t (e j)).raw.middle := by split at a <;> grind [not_mem]
      exact ⟨fun z => ⟨z.1,z.2,u⟩,fun z => ⟨z.1,z.2.1⟩⟩

def ActiveBench.hidden (v : ActiveBench δ D m P b s t q) :
    Work δ D m (fun i => Machine.hidden (t i).site) := by
  have f (i : I) := (v.done i).raised (v.per.pos i)
  have r := v.full.right.right.right.right.right
  have a : Work δ D m (fun i => (t i).active.index) :=
    Batch.grow v.full.right.right.right.left (fun i => (f i).carried) v.added
  have y : Work δ D m (fun i => catalog (t i).raw.pure) :=
    BookBatch.grow (a:=fun i => pairOf (s i) (t i) (fun x => x.raw.pure))
      (P:=P) (fun i => (f i).seen) v.full.right.right.right.right.left v.raw
  have j := Batch.grow r.left (t:=fun i => (t i).site.base.held)
    (fun i => (f i).held.2.2) (Batch.unionChange v.raw.base v.raw.mid r.left)
  have z := Batch.grow r.right.left (t:=fun i => (t i).site.base.margin)
    (fun i => (f i).margin.2.2) (Batch.unionChange v.raw.side v.added r.right.left)
  have l := Batch.grow r.right.right (t:=fun i => (t i).site.shadow)
    (fun i => ((v.done i).shadows (v.per.pos _)).2.2) v.shadow
  refine (((SignalRead.empty D).read.weaken v.pos).both (((Fast.bitConst D true).weaken
    v.pos).both (a.both (y.both (j.both (z.both l)))))).eq ?_
  intro i
  obtain ⟨_,_,_,h⟩ := (v.done i).renew
  simp only [Machine.hidden,Station.active,Station.raw,signList,h]
  rfl

end Two.Machine
