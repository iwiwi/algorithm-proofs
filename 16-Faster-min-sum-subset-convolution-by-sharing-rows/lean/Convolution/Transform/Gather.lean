module

public import Convolution.Transform.GridCost

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A recursion returns its answers as an ordered list. Pair that
list with the row indices, build a trie by row, then materialize the
rectangular table needed by the last transform. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n h m : I → Nat} {x : I → A}

omit [Model A] [Model B] in
theorem zip_entries (l : List A) (f : A → B) :
    l.zip (l.map f) = l.map (fun a => (a,f a)) := by
  induction l <;> simp [*]

omit [Model A] [Model B] in
theorem group_mem [DecidableEq A] {l : List (A × B)} {a : A} {v : B} :
    v ∈ group l a ↔ (a,v) ∈ l := by
  simp [group]

omit [Model A] [Model B] in
theorem group_head [DecidableEq A] {l : List (A × B)} {a : A} {v : B} (defaultB : B)
    (h : (a,v) ∈ l) (unique : ∀ w, (a,w) ∈ l → w = v) :
    (group l a).headD defaultB = v := by
  have hl := group_mem.mpr h
  have hv (w) (hw : w ∈ group l a) : w = v := unique w (group_mem.mp hw)
  cases e : group l a with
  | nil => simp [e] at hl
  | cons w l => exact hv w (by simp [e])

namespace Shifts

def numbered {T : Type} (h : Nat) (f : Nat → T) :=
  (List.range h).map fun i => (i,f i)

omit [Model B] in
theorem numbered_read {h i : Nat} (f : Nat → B) (fallback : B) (hi : i<h) :
    (group (numbered h f) i).headD fallback = f i := by
  apply group_head
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  intro w hw
  obtain ⟨a,_,e⟩ := List.mem_map.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

def group_rows {f : I → Nat → B} (hh : Known n x h)
    (values : Fast n x (fun i => (List.range (h i)).map (f i))) :
    Work n x (fun i => group (numbered (h i) (f i))) h := by
  let R i := List.range (h i)
  let V i := (R i).map (f i)
  have zw : Within n (fun i => (R i).length+1) h := by
    simp only [R,List.length_range]
    exact (Within.refl _ _).add ((Poly.const 1).within _)
  have t := (hh.range.both (values.work _)).thenDo ((Work.zip R V).budget zw)
  have hb : Batch n x (fun i => numbered (h i) (f i)) h :=
    ⟨t.change (fun _ => zip_entries ..),by simp [numbered]; exact Within.refl _ _⟩
  apply hb.group
  apply hh.small.reindex Sigma.fst |>.le
  intro p
  obtain ⟨j,hj,he⟩ := List.mem_map.mp p.2.property
  rw [← he]
  exact Nat.le_of_lt (List.mem_range.mp hj)

def gather {f : I → Nat → Nat → Int} {d : I → Nat → Int}
    (hh : Known n x h) (hm : Known n x m) (ph : ∀ i, 0<h i) (pm : ∀ i, 0<m i)
    (values : Fast n x (fun i => (List.range (h i)).map (f i)))
    (fallback : Fast n x d)
    (sf : ShortTable (fun p : I × Nat => n p.1) (fun p => f p.1 p.2)) :
    Work n x (fun i => array (h i) (m i) (f i)) (fun i => h i*m i) := by
  let y i := group (numbered (h i) (f i))
  let X i := (x i,y i)
  let L i := grid (h i) (m i)
  apply ((group_rows hh values).weaken (b := fun i => h i*m i)
    (fun i => Nat.le_mul_of_pos_right _ (pm i))).save
  apply materialize (hh.attach y) (hm.attach y) ph pm
  have z := (short_grid hh.small hm.small).arg X
  have r := (Fast.id (n := n) X).snd.member L
  have row := ((r.get z.fst).head ((fallback.attach y).member L)).change
    (y' := fun p => f p.1 p.2.val.1) (fun p => numbered_read _ _ (mem_grid.mp p.2.property).1)
  exact row.read (sf.pull fun p : Entry h m => (p.1,p.2.val.1)) z.snd

end Shifts
end MSSC
