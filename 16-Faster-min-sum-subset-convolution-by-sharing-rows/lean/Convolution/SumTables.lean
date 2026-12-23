module

public import Convolution.Dense.UnionCost

@[expose] public section
set_option autoImplicit false

/-! Combining explicitly enumerated tables by addition, with all record costs. -/

namespace MSSC
variable {A B C D I : Type} [Model A] [Model B] [Model C] [Model D] {n b c d : I → Nat} {x : I → A}
    {xs : I → List B} {ys : I → List C}

omit [Model B] in
theorem ShortRows.flat [Sized C] {f : I → B → List C}
    (h : ShortRows (fun p : AtList xs => n p.1) (fun p => f p.1 p.2.val)) :
    ShortRows n (fun i => (xs i).flatMap (f i)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, fun ⟨i,z,hz⟩ => ?_⟩
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hz
  exact hk ⟨⟨i,u,hu⟩,z,h⟩

def Batch.flatPoly {f : I → B → List C} (h : Batch n x xs b)
    (hl : Poly n (fun i => (xs i).length))
    (hf : Batch (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => b p.1)) :
    Batch n x (fun i => (xs i).flatMap (f i)) b := by
  apply h.flat (w := fun i _ => b i) hf
  simp only [mass_const]
  exact ((Within.refl n b).factor hl).mono fun _ => Nat.le_of_eq (Nat.mul_comm ..)

def Work.eachPoly {f : I → B → C} (h : Work n x xs b)
    (hl : Poly n (fun i => (xs i).length))
    (hf : Work (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => b p.1)) :
    Work n x (fun i => (xs i).map (f i)) b := by
  apply h.collect (w := fun i _ => b i) hf
  simp only [mass_const]
  exact Within.ofFactor hl fun _ => Nat.le_refl _

/-- A table can be scanned over an independently enumerable domain. -/
def entries (ys : List C) (f : C → Int) := ys.map fun y => (y,f y)

def Batch.entries [Sized C] {f : I → C → Int} (h : Batch n x ys b)
    (hs : ShortRows n ys) (hf : Work n x f b) :
    Batch n x (fun i => MSSC.entries (ys i) (f i)) b := by
  apply Batch.bind hf.keep
  have hv : Fast n (fun i => (x i,f i)) f := (Fast.id _).snd
  apply (h.attach f).map
  exact (Fast.id _).snd.pair ((hv.member ys).get (hs.arg (fun i => (x i,f i))))

theorem ShortRows.entries [Sized C] {f : I → C → Int} (h : ShortRows n ys)
    (hf : ShortTable n f) : ShortRows n (fun i => MSSC.entries (ys i) (f i)) :=
  ShortRows.image (Small.pair h ((hf.pull Sigma.fst).read _))

omit [Model C] [Model B] in
theorem ShortTable.total {f : I → B → C → Int} (hl : Small n (fun i => (xs i).length))
    (hf : ShortTable (fun p : AtList xs => n p.1) (fun p => f p.1 p.2.val)) :
    ShortTable n (fun i y => MSSC.total (xs i) (fun u => f i u y)) := by
  apply Small.sum (xs := fun p : I × C => xs p.1) (g := fun p u => f p.1 u p.2)
    (hl.reindex Prod.fst)
  exact Small.reindex hf (fun p : AtList (fun p : I × C => xs p.1) =>
    (⟨p.1.1,p.2⟩,p.1.2))

omit [Model C] in
theorem ShortTable.add {f g : I → C → Int} (hf : ShortTable n f) (hg : ShortTable n g) :
    ShortTable n (fun i y => f i y + g i y) := Small.iadd hf hg

theorem ShortTable.scatter [Sized B] [DecidableEq B] {l : I → List (B × Int)}
    (hl : Small n (fun i => (l i).length)) (hs : ShortRows n l) :
    ShortTable n (fun i => MSSC.scatter (l i)) := by
  have h : ShortTable (fun p : AtList l => n p.1)
      (fun p z => if p.2.val.1 = z then p.2.val.2 else 0) := by
    obtain ⟨e,he⟩ := Small.snd hs
    refine ⟨e, fun ⟨p,z⟩ => ?_⟩
    refine Nat.le_trans (bits_mono
      (a := (if p.2.val.1 = z then p.2.val.2 else 0).natAbs)
      (b := p.2.val.2.natAbs) ?_) (he p)
    split <;> simp
  have hw := ShortTable.total (f := fun _ v z => if v.1 = z then v.2 else 0) hl h
  have he : (fun i => MSSC.scatter (l i)) = (fun i y =>
      MSSC.total (l i) fun u => if u.1 = y then u.2 else 0) := funext fun i => funext (scatter_apply _)
  rw [he]; exact hw

def Batch.sumTables [Sized C] [DecidableEq C] {f : I → B → C → Int}
    (h : Batch n x xs b) (hl : Poly n (fun i => (xs i).length)) (hb : Small n b)
    (v : Batch n x ys b) (hs : ShortRows n ys) (hu : ∀ i, (ys i).Nodup)
    (w : Work (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => b p.1))
    (sf : ShortTable (fun p : AtList xs => n p.1) (fun p => f p.1 p.2.val))
    (off : ∀ i u, u ∈ xs i → ∀ z, z ∉ ys i → f i u z = 0) :
    Work n x (fun i z => total (xs i) (fun u => f i u z)) b := by
  let g i u := MSSC.entries (ys i) (f i u)
  have h' := h.flatPoly (f := g) hl
    ((v.member xs).entries (hs.pull Sigma.fst) w)
  have sr := ShortRows.flat (f := g) (xs := xs) (n := n)
    ((hs.pull Sigma.fst).entries sf)
  apply (h'.scatter sr (Small.ofWithin h'.count hb)).change
  intro i; funext z
  rw [scatter_apply,total_flatMap]
  apply total_congr
  intro u hu'
  unfold g MSSC.entries
  rw [← scatter_apply,tabulate (hu i)]
  split
  · rfl
  · exact (off i u hu' z ‹_›).symm

end MSSC
