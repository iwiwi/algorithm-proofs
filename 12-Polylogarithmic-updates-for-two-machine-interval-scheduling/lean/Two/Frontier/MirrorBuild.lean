module
public import Two.Frontier.MirrorPut

@[expose] public section
namespace Two.Machine
open Keys Cell

variable {δ : Nat} {I : Type} {D : Context I} {P : I → Int} {s d t : I → Keys}
  {m : I → Nat} {f g : I → Int → Int}

def sheetNew (p : Period δ D P) (s₀ : SetRead δ D s)
    (h : ∀ i, Inside (P i) (s i))
    (c : ∀ i, Circle (P i) (f i)) (v : Fibre δ D P f) (a : Batch δ D m s) :
    Work δ D m (fun i => sheet (P i) (s i) (f i)) := by
  apply (a.transmit p v.forward).save δ
  intro E e y
  have q : Work δ E m (fun i => sample (P i) (s i) (f i)) := by
    apply y.build (v:=fun i z => num (pre (P i) (s i) (f i) z))
    intro J F j k z _ w
    exact (Stored.ceil (Stored.atCtx s₀ (e.comp k)) (p.read.atCtx (e.comp k))
      (v.back (e.comp k) w)).read
  apply q.save δ
  intro F k x
  have l := e.comp k
  apply (x.weaken a.pos).both
  apply (y.atCtx k).swapPairs (old:=fun _ _ => nil)
    (new:=fun i => inverted (P i) (s i) (f i) (transmit (P i) (f i) (s i))) true
    (p.atCtx l) h c ((v.forward l (Word.int _ 0)).small) x ((Fast.empty F).weaken a.pos)
  · intro i j n; rw [inverted,entries]; exact (ite_eq_right n).symm
  · exact fun _ _ h => h
  exact fun i _ u => inverted_at (p.pos i) (h i) (c i) u

def sheetRepair (p : Period δ D P) (fresh : SetRead δ D t)
    (hs : ∀ i, Inside (P i) (s i)) (ht : ∀ i, Inside (P i) (t i))
    (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (move : ∀ i, Alters (P i) (s i) (d i) (f i) (g i))
    (old : Fast δ D (fun i => sheet (P i) (s i) (f i)))
    (v : Fibre δ D P f) (w : Fibre δ D P g)
    (q : Batch δ D m (fun i => Two.dirty (P i) (d i) (s i) (t i) (f i) (g i))) :
    Work δ D m (fun i => sheet (P i) (t i) (g i)) := by
  apply q.save δ
  intro E e z
  have y := sampleMany (p.atCtx e) (Stored.atCtx fresh e) hs ht v.ok w.ok sub move
    (old.left.atCtx e) (w.atCtx e) z
  apply y.save δ
  intro F k a
  have u := e.comp k
  have l := p.atCtx u
  have z := z.atCtx k
  have b := old.atCtx u
  let s₀ := fun i => transmit (P i) (f i) (s i)
  let t₀ := fun i => transmit (P i) (g i) (t i)
  let change := fun i => Two.dirty (P i) (d i) (s i) (t i) (f i) (g i)
  have mid : Work δ F m (fun i => dict (inverted (P i) (s i) (f i) ((s₀ i).diff (change i)))) := by
    apply (z.relevant b.left).swapPairs
      (old:=fun i => inverted (P i) (s i) (f i) (s₀ i)) false l hs v.ok
      (v.forward u (Word.int _ 0)).small b.left (b.right.weaken q.pos)
    · exact fun _ _ r => inverted_outside _ _ _ _ _ r
    · exact fun _ _ r => ((mem_joined ..).mp r).1
    exact fun i _ r => inverted_off (p.pos i) (hs i) (v.ok i) r
  have same : Work δ F m (fun i => dict (inverted (P i) (t i) (g i) ((t₀ i).diff (change i)))) :=
    mid.eq (fun i => congrArg dict (inverted_same (p.pos i) (hs i) (ht i) (v.ok i) (w.ok i)
      (fun _ h => (move i).sample (p.pos i) (hs i) (ht i) (v.ok i) (w.ok i) (sub i) h)))
  apply (a.weaken q.pos).both
  apply (z.relevant a).swapPairs (new:=fun i => inverted (P i) (t i) (g i) (t₀ i)) true l ht w.ok
    (w.forward u (Word.int _ 0)).small a same
  · exact fun _ _ r => (inverted_outside _ _ _ _ _ r).symm
  · exact fun _ _ r => ((mem_joined ..).mp r).1
  exact fun i _ r => inverted_at (p.pos i) (ht i) (w.ok i) ((mem_joined ..).mp r).1

end Two.Machine
