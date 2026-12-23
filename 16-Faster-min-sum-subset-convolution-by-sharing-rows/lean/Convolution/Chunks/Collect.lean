module

public import Convolution.Chunks.Bundle

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Collecting the results of a polynomial number of calls.
We materialize the product and add the answer tables pointwise. -/

namespace MSSC.Chunks
open Wide

variable {I A B : Type} [Model A] [Model B] {n k d w : I → Nat} {x : I → A}
    {u : I → Data} {c : I → Int} {l : I → List B}

def jobs (a : Fast n x (fun i => (u i).tags)) (h : Poly n (fun i => (u i).tags.length)) :
    Fast n x (fun i => (u i).jobs) := by
  have b := guardList (n:=n) x
  have g : Batch n x (fun i => (u i).tags) (fun _ => 1) := ⟨a,h.within _⟩
  have r : Batch n x (fun _ => guards) (fun _ => 1) := ⟨b.fast,b.small.length.within _⟩
  exact (g.cross r ((h.mul b.small.length).within _)).code

theorem job_count (h : Poly n (fun i => (u i).tags.length)) :
    Poly n (fun i => (u i).jobs.length) := by
  simp only [Data.jobs,length_cross]
  exact h.mul (.const _)

def Bundle.lock (h : Bundle n k x d w u) :
    let L := fun i => (u i).lock (d i) (w i)
    Certified (Act n (fun i => pace (d i)) x L (fun i => k i * peakRate (d i))) (Small n L) := by
  intro L
  let l i := (u i).jobs
  let f i (p : Int × Int) := Wide.chosen ((u i).ask (d i) (w i) p.1 p.2)
  let v i := (l i).map (f i)
  have cnt := job_count h.count
  have hf := jobs (u:=u) h.get.snd.snd.snd h.count
  obtain ⟨a,b⟩ := (h.member l).choose (Fast.id _).snd.fst
    (fun z => (mem_cross.mp z.2.property).1) (Fast.id _).snd.snd
    (fun z => guard_iff.mp (mem_cross.mp z.2.property).2)
  have p := (hf.act (fun i => pace (d i)) _).collect (f:=f) (w:=fun i _ => k i*peakRate (d i))
    a (poly_bill cnt _)
  have hv : Small n v := Small.list (by simp only [v,List.length_map]; exact cnt)
    (ShortRows.image (f:=f) b)
  exact ⟨p.finish ((Fast.id _).see hv).prod.fast,hv.prod⟩

def read_sum {f : I → B → Table} {s : I → Mask}
    (v : Fast n x (fun i => (l i).map (f i))) (key : Known n x s)
    (cnt : Poly n (fun i => (l i).length))
    (sz : ShortTable (fun z : AtList l => n z.1) (fun z => f z.1 z.2.val)) :
    Known n x (fun i => total (l i) (fun a => f i a (s i))) := by
  let y i := (l i).map (f i)
  let g i a := f i a (s i)
  have h := v.map (f:=fun i (a : Table) => a (s i))
    (by simp only [List.length_map]; exact cnt) ((Fast.id _).snd.get (key.member y))
  have hv : Fast n x (fun i => (l i).map (g i)) :=
    h.change fun i => by simp only [List.map_map,Function.comp_def,g]
  have hs : Small n (fun i => (l i).map (g i)) :=
    Small.list (by simp only [List.length_map]; exact cnt)
      (ShortRows.image (f:=g) (sz.read (fun z => s z.1)))
  exact (hv.see hs).sum

omit [Model B] in
theorem table_sum {f : I → B → Table}
    (cnt : Poly n (fun i => (l i).length))
    (sz : ShortTable (fun z : AtList l => n z.1) (fun z => f z.1 z.2.val)) :
    ShortTable n (fun i s => total (l i) (fun a => f i a s)) := by
  let r (p : I × Mask) := l p.1
  apply Small.sum (xs:=r) (g:=fun p a => f p.1 a p.2) (cnt.small.reindex Prod.fst)
  exact Small.reindex sz (fun z : AtList r => (⟨z.1.1,z.2⟩,z.1.2))

def foldReplies {f : I → B → Table} (hd : Param n x d)
    (v : Fast n x (fun i => (l i).map (f i)))
    (cnt : Poly n (fun i => (l i).length))
    (sz : ShortTable (fun z : AtList l => n z.1) (fun z => f z.1 z.2.val)) :
    Work n x (fun i => support (cube (d i)) (fun s => total (l i) (fun a => f i a s)))
      (fun i => peakRate (d i)) := by
  let m i := cube (d i)
  have hs := ShortRows.cube hd.poly
  have g := read_sum (l:=fun z : AtList m => l z.1) (f:=fun z => f z.1) (v.member m)
    (hs.arg x) (cnt.reindex Sigma.fst) (sz.pull (fun z : AtList (fun z : AtList m => l z.1) => ⟨z.1.1,z.2⟩))
  exact ((hd.fast.cube hd.poly).support (v:=fun i s => total (l i) (fun a => f i a s))
    hs hd.pow2.small (fun _ => nodup_cube _) g).weaken (fun i => cube_peak (d i))

def Bundle.answer (h : Bundle n k x d w u) (b : Fast n x c) (hb : ∀ i, near (c i)) :
    let y := fun i => (u i).answer (d i) (w i) (c i)
    Certified (Act n (fun i => pace (d i)) x y (fun i => k i * peakRate (d i))) (ShortTable n y) := by
  intro y
  let l i := (u i).tags
  let f i t := ((u i).ask (d i) (w i) t (c i)).result
  let v i := (l i).map (f i)
  let m i := cube (d i)
  let X i := (x i,v i)
  obtain ⟨a,sz⟩ := (h.member l).evaluate (Fast.id _).snd (fun z => z.2.property)
    (b.member l) (fun _ => hb _)
  have p := (h.get.snd.snd.snd.act (fun i => pace (d i)) (fun i => k i * peakRate (d i))).collect (f:=f)
    (w:=fun i _ => k i * peakRate (d i)) a (poly_bill h.count _)
  have z := foldReplies (l:=l) (f:=f) (h.dim.attach v) (Fast.id X).snd h.count sz
  have r := (table_sum (l:=l) (f:=f) h.count sz).wrap m
  exact ⟨p.saveLocal (z.budget h.shelf.once),r⟩

end MSSC.Chunks
