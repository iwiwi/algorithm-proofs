module
public import Planar.HInsert

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

def Ptr (p : Names) (i : Nat) (x : Cell) := p.knows x ∧ i = p.id x
def Room (K : Nat) (s : Store) (p : Names) (n : Nat) := Valid K s p ∧ load s p + n ≤ K

structure Growth (K : Nat) (s : Store) (p : Names) (t : Store) (q : Names) (n : Nat) : Prop where
  ok : Valid K t q
  prev : p.extendsTo q
  root : t.root = s.root
  load : Heap.load t q ≤ Heap.load s p + n

def Builds (K : Nat) (s : Store) (p : Names) (n : Nat) (r : Store × Nat) (x : Cell) :=
  ∃ q, Growth K s p r.1 q n ∧ Ptr q r.2 x

variable {K n m a i j : Nat} {s t u : Store} {p q r : Names} {x y : Cell} {z : Store × Nat}

theorem Ptr.holds (h : Ptr p i x) : p.Holds i := ⟨x,h.1,h.2.symm⟩
theorem Ptr.ofMem (h : p.knows x) : Ptr p (p.id x) x := ⟨h,rfl⟩
theorem Ptr.ofNil (b : Valid K s p) : Ptr p 0 nil := ⟨.inl rfl,b.null.symm⟩
theorem Ptr.addr (h : Ptr p i x) (b : Valid K s p) : i ≤ K := h.2.symm ▸ b.range h.1
theorem Ptr.slot (h : Ptr p i x) (b : Valid K s p) : s.slot i = p.node x := by
  rw [h.2,b.get h.1]

theorem Growth.lift (h : Growth K s p t q n) (g : Ptr p i x) : Ptr q i x :=
  ⟨(h.prev _ g.1).1,g.2.trans (h.prev _ g.1).2.symm⟩

theorem Growth.thenDo (h : Growth K s p t q n) (g : Growth K t q u r m) :
    Growth K s p u r (n+m) :=
  ⟨g.ok,h.prev.trans g.prev,g.root.trans h.root,by have := h.load;have := g.load;omega⟩

theorem Growth.atMost (h : Growth K s p t q n) (l : n ≤ m) : Growth K s p t q m :=
  ⟨h.ok,h.prev,h.root,Nat.le_trans h.load (Nat.add_le_add_left l _)⟩

theorem Growth.refl (b : Valid K s p) (n : Nat) : Growth K s p s p n :=
  ⟨b,p.refl,rfl,Nat.le_add_right ..⟩

theorem Room.after (h : Room K s p a) (g : Growth K s p t q n) (l : n+m ≤ a) :
    Room K t q m := ⟨g.ok,by have := g.load;have := h.2;omega⟩

theorem Room.less (h : Room K s p n) (l : m ≤ n) : Room K s p m :=
  ⟨h.1,by have := h.2;omega⟩

theorem Builds.atMost (h : Builds K s p n z x) (l : n ≤ m) : Builds K s p m z x := by
  obtain ⟨q,y,b⟩ := h;exact ⟨q,y.atMost l,b⟩
theorem Growth.also (h : Growth K s p t q n) (g : Builds K t q m z x) (l : n+m ≤ a) :
    Builds K s p a z x := by
  obtain ⟨r,y,b⟩ := g;exact ⟨r,(h.thenDo y).atMost l,b⟩
theorem Builds.keep (b : Valid K s p) (v : Ptr p i x) (n) : Builds K s p n (s,i) x :=
  ⟨p,Growth.refl b _,v⟩

theorem Room.make (h : Room K s p 3) (v : p.edge x) (d : x ≠ nil) :
    Builds K s p 3 (s.make (p.node x)) x := by
  have b := h.1
  by_cases g : x ∈ p.L
  · simp only [Store.make,b.table _ g,ite_eq_right (b.positive g)]
    exact Builds.keep b (Ptr.ofMem (.inr g)) _
  have k := h.2
  have c := b.capacity
  unfold load at k
  cases q : s.unused with
  | nil => rw [q,List.length_nil] at c;omega
  | cons i rest =>
    have a : Add K s p x i rest := ⟨b,d,v,g,q⟩
    simp only [Store.make,b.cold v g,ite_true,q]
    refine ⟨p.plus x i,⟨a.valid,a.keep,rfl,?_⟩,⟨.inr List.mem_cons_self,Names.freshId.symm⟩⟩
    simp only [load,Names.plus,Store.install,List.length_cons];omega

theorem Room.link (h : Room K s p 3) (v : Ptr p i x) (w : Ptr p j y) :
    Builds K s p 3 (s.link i j) (pair x y) := by
  rw [v.2,w.2]
  exact h.make (x:=pair x y) ⟨v.1,w.1⟩ (by intro e;contradiction)

end Planar.SCPU.Heap
