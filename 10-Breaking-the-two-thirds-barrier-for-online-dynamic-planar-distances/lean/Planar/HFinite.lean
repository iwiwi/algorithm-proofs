module
public import Planar.HTarget

@[expose] public section

namespace Planar.SCPU.Heap
variable {K i j : Nat} {s t : Store}

theorem buffer {X Y : Type} (read : X → Y) (zero : X) (l : List Y) (n : l.length ≤ K)
    (h : ∀ y ∈ l, ∃ x, read x = y) :
    ∃ b : Buffer K X, b.contents read = l := by
  have p (i : Fin l.length) : ∃ x, read x = l.get i := h _ (List.get_mem ..)
  let g : Fin K → X := fun i =>
    if a : i.val < l.length then Classical.choose (p ⟨i.val,a⟩) else zero
  let b : Buffer K X := ⟨⟨l.length,Nat.lt_succ_of_le n⟩,g⟩
  refine ⟨b,List.ext_getElem (by simp [Buffer.contents,b]) ?_⟩
  intro i e v
  simp only [Buffer.contents,List.getElem_ofFn,b,g,Fin.val_castLE,dite_eq_left v]
  exact Classical.choose_spec (p ⟨i,v⟩)

theorem Tag.undo (x : Tag) : Tag.read x.encode = x := by
  cases x with
  | digit b c => cases b <;> cases c <;> rfl
  | _ => rfl

theorem Store.extensional (a : ∀ i, s.slot i = t.slot i)
    (b : ∀ f, s.table f = t.table f) (c : ∀ i, s.refs i = t.refs i)
    (d : s.unused = t.unused) (e : s.todo = t.todo) (f : s.root = t.root) : s = t := by
  have p := funext a;have q := funext b;have r := funext c
  cases s;cases t;simp only at *;subst_vars;rfl

theorem Fits.bank (h : Fits K s) : ∃ b : Bank K, b.unpack = s := by
  obtain ⟨u,d⟩ := buffer Fin.val (0 : Addr K) s.unused h.unused
    (fun i l => ⟨⟨i,Nat.lt_succ_of_le (h.free i l)⟩,rfl⟩)
  obtain ⟨v,e⟩ := buffer Fin.val (0 : Addr K) s.todo h.pending
    (fun i l => ⟨⟨i,Nat.lt_succ_of_le (h.tasks i l)⟩,rfl⟩)
  let b : Bank K := {
    slot i := ⟨(s.slot i).tag.encode,⟨(s.slot i).l,Nat.lt_succ_of_le (h.keys _).1⟩,
      ⟨(s.slot i).r,Nat.lt_succ_of_le (h.keys _).2⟩⟩
    dir a l r := ⟨s.table ⟨Tag.read a,l,r⟩,Nat.lt_succ_of_le (h.entries _)⟩
    refs i := ⟨s.refs i,Nat.lt_succ_of_le (h.votes _)⟩
    free := u
    todo := v
    root := ⟨s.root,Nat.lt_succ_of_le h.root⟩ }
  refine ⟨b,Store.extensional ?_ ?_ ?_ d e rfl⟩
  · intro i
    simp only [b,Bank.unpack,Tag.undo]
    split
    · rfl
    exact (h.slots i (by omega)).symm
  · intro a
    simp only [b,Bank.unpack,Tag.undo]
    split
    · rfl
    rename_i k
    exact (Classical.byContradiction fun n => k (h.domain a n)).symm
  · intro i
    simp only [b,Bank.unpack]
    split
    · rfl
    exact (h.ceiling i (by omega)).symm

end Planar.SCPU.Heap
