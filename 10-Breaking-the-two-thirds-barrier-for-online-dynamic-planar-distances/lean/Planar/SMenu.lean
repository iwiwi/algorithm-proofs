module
public import Planar.SCheck

@[expose] public section

namespace Planar.SCPU
open QCircuit Cell Credit
open scoped Classical

structure Menu (A : Type) where
  code : A → Cell
  list : List A
  full : ∀ x, x ∈ list

namespace Menu
variable {A B : Type}

def bool : Menu Bool := ⟨bit,[false,true],by intro x;cases x <;> simp⟩
def fin (n : Nat) : Menu (Fin n) := ⟨fun x => nat x.val,(Index.fin n).list,(Index.fin n).all⟩

theorem numbers (n : Nat) : (fin n).list.map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp [fin,Index.length]
  · intro i h k
    simp only [List.getElem_map,List.getElem_range,fin,Index.list,Index.fin,List.getElem_ofFn];rfl

def product (v : Menu A) (w : Menu B) : Menu (A × B) where
  code x := pair (v.code x.1) (w.code x.2)
  list := v.list.flatMap (fun x => w.list.map (Prod.mk x))
  full x := List.mem_flatMap.mpr ⟨_,v.full x.1,List.mem_map.mpr ⟨_,w.full x.2,rfl⟩⟩

theorem size_product (v : Menu A) (w : Menu B) :
    (v.product w).list.length = v.list.length * w.list.length := by
  unfold product
  dsimp only
  induction v.list with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,ih];omega

variable (m : Menu A) (p : A → Prop)

noncomputable def kept := m.list.filter fun x => decide (p x)

theorem found (h : ∃ x, p x) : m.kept p ≠ [] := by
  obtain ⟨x,s⟩ := h
  intro l
  exact List.filter_eq_nil_iff.mp l _ (m.full x) (decide_eq_true s)

noncomputable def find (h : ∃ x, p x) := (m.kept p).head (m.found p h)

theorem ok (h : ∃ x, p x) : p (m.find p h) :=
  of_decide_eq_true (List.mem_filter.mp (List.head_mem (m.found p h))).2

theorem header (h : ∃ x, p x) : (seq m.code (m.kept p)).head = m.code (m.find p h) := by
  unfold find
  generalize m.found p h = t
  generalize m.kept p = l at *
  cases l <;> first | contradiction | rfl

theorem hit : (!(seq m.code (m.kept p)).nilp) = true ↔ ∃ x, p x := by
  have t : ∀ l : List A, (!(seq m.code l).nilp) = true ↔ l ≠ [] := by
    intro l;cases l <;> simp
  rw [t]
  refine ⟨fun h => ?_,m.found p⟩
  exact ⟨_,of_decide_eq_true (List.mem_filter.mp (List.head_mem h)).2⟩

end Menu
namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {A B : I → Type}
    {m : ∀ i, Menu (A i)} {v : ∀ i, Menu (B i)} {n : I → Nat}

structure Browse (G : Ctx I) {A : I → Type} (m : ∀ i, Menu (A i)) : Prop where
  list : G.Fast (fun i => seq (m i).code (m i).list)
  few : G.Small (fun i => (m i).list.length)

theorem Browse.pull (a : G.Browse m) (h : Access G H f) :
    H.Browse (A:=fun i => A (f i)) (fun i => m (f i)) := ⟨a.list.pull h,a.few.pull h⟩

theorem Browse.bool (G : Ctx I) : G.Browse (A:=fun _ => Bool) (fun _ => Menu.bool) :=
  ⟨G.null.pair ((Test.const G true).asFast.pair G.null),Small.const G 2⟩

theorem Browse.fin (v : G.Idx n) (k : G.Small n) :
    G.Browse (fun i => Menu.fin (n i)) := by
  refine ⟨(v.range.quick k).same ?_,k.le ?_⟩
  · intro i;rw [←Menu.numbers,seq_map];rfl
  · simp [Menu.fin,Index.length]

abbrev looking (G : Ctx I) {A : I → Type} (m : ∀ i, Menu (A i)) :=
  G.atItem (fun i => (m i).list) (fun i => (m i).code)

theorem Browse.access (_ : G.Browse m) : Access G (G.looking m) Item.i := item_access ..
theorem Browse.code (_ : G.Browse m) : (G.looking m).Fast (fun j => (m j.i).code j.x) :=
  item_code ..

theorem Browse.product (u : G.Browse m) (w : G.Browse v) :
    G.Browse (fun i => (m i).product (v i)) := by
  refine ⟨?_,(u.few.mul w.few).le (by simp [Menu.size_product])⟩
  let y : ∀ i, A i × B i → Cell := fun i t => pair ((m i).code t.1) ((v i).code t.2)
  let p : ∀ i, A i → List (A i × B i) := fun i x => (v i).list.map (Prod.mk x)
  apply Paid.quick (flatten u.list y p ?_)
  · apply (u.few.add (w.few.mul u.few)).le
    intro i;simp [p,total_const]
  · let a := w.pull u.access
    have r := mapLinear a.list (fun j z => pair ((m j.i).code j.x) ((v j.i).code z))
      ((u.code.pull a.access).pair a.code)
    exact (r.le (by simp [p])).same (by intro j; simp only [p,seq_map];rfl)

open scoped Classical
variable {p : ∀ i, A i → Prop}

theorem Browse.keep (u : G.Browse m) (p : ∀ i, A i → Prop)
    (t : (G.looking m).Check (fun j => p j.i j.x)) :
    G.Fast (fun i => seq (m i).code ((m i).kept (p i))) :=
  (keepList u.list (fun i x => decide (p i x)) t.bool).quick u.few

theorem Browse.search (u : G.Browse m) (p : ∀ i, A i → Prop)
    (t : (G.looking m).Check (fun j => p j.i j.x)) :
    G.Check (fun i => ∃ x, p i x) :=
  (u.keep p t).empty.neg.check (fun _ => Menu.hit ..)

theorem Browse.all (u : G.Browse m) (p : ∀ i, A i → Prop)
    (t : (G.looking m).Check (fun j => p j.i j.x)) :
    G.Check (fun i => ∀ x, p i x) :=
  (u.search (fun i x => ¬p i x) t.neg).neg.same (by simp)

theorem Browse.find (u : G.Browse m) (p : ∀ i, A i → Prop) (k : ∀ i, ∃ x, p i x)
    (t : (G.looking m).Check (fun j => p j.i j.x)) :
    G.Fast (fun i => (m i).code ((m i).find (p i) (k i))) :=
  (u.keep p t).left.same (fun _ => Menu.header ..)

end Ctx
end Planar.SCPU
