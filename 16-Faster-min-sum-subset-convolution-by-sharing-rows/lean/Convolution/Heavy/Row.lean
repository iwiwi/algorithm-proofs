module

public import Convolution.Heavy.Residues

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Access to one nonempty row. The numerical bound for a list length
does not grant the program a length instruction at zero cost. -/

namespace MSSC.Heavy

open Wide

structure Row {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (s : I → Mask) (l : I → List Item) where
  data : Given n x q
  valid : ∀ i, s i ∈ cube (q i).n
  key : Fast n x s
  get : Fast n x l
  pos : ∀ i, 0 < (l i).length
  eligible : ∀ i a, a ∈ l i → Eligible (s i) a
  small : Small n (fun i => (l i).length)

variable {A B I J : Type} [Model A] [Model B] {n : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {a : I → Item} {l : I → List Item}

theorem sides {a : Item} {s : Mask} {d : Nat} (hs : s ∈ cube d) (h : Eligible s a) :
    a.left ∈ cube d ∧ a.right ∈ cube d :=
  ⟨mem_cube.mpr (h.1.len.1.trans (mem_cube.mp hs)),
   mem_cube.mpr (h.1.len.2.trans (mem_cube.mp hs))⟩

theorem item_small (d : I → Nat) (hd : Poly n d) (hs : ∀ i, s i ∈ cube (d i))
    (ha : ∀ i, Eligible (s i) (a i)) : Small n a := by
  have b := ShortRows.cube hd
  have t : Small n (fun i => (a i).flag) := Small.int ((Small.const 1).le fun i => by
    rcases (ha i).2 with h|h <;> rw [h] <;> decide)
  exact Small.pair (b.at_mem (y:=fun i => (a i).left) fun i => (sides (hs i) (ha i)).1)
    ((b.at_mem (y:=fun i => (a i).right) fun i => (sides (hs i) (ha i)).2).pair t)

def emptyItem (x : I → A) : Fast n x (fun _ => blank) :=
  (Fast.nil _ _).pair ((Fast.nil _ _).pair (.lit _ 0))

def Given.value (h : Given n x q) (ha : Known n x a) :
    Long n (width q) x (fun i => (q i).val (a i)) := by
  have z := h.get.snd.snd
  have u := Long.read (z.fst.get ha.fst) (fun i => bound_digit ((q i).left _))
    (.refl n (width q))
  have v := Long.read (z.snd.get ha.snd.fst) (fun i => bound_digit ((q i).right _))
    (.refl n (width q))
  exact (u.add v).add ((Long.short ha.snd.snd (width q)).up h.wid (.refl _ _))

namespace Row

def pull (h : Row n x q s l) (f : J → I) :
    Row (fun j => n (f j)) (fun j => x (f j)) (fun j => q (f j))
      (fun j => s (f j)) (fun j => l (f j)) :=
  ⟨h.data.pull f,fun _ => h.valid _,h.key.pull f,h.get.pull f,fun _ => h.pos _,
    fun _ => h.eligible _,h.small.reindex f⟩

def attach (h : Row n x q s l) (y : I → B) : Row n (fun i => (x i,y i)) q s l :=
  ⟨h.data.attach y,h.valid,h.key.attach y,h.get.attach y,h.pos,h.eligible,h.small⟩

def member (h : Row n x q s l) (v : I → List B) :
    Row (fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val)) (fun z => q z.1)
      (fun z => s z.1) (fun z => l z.1) :=
  (h.pull Sigma.fst).attach _

theorem short (h : Row n x q s l) : ShortRows n l :=
  item_small (s:=fun z : AtList l => s z.1) _ (h.data.poly.reindex Sigma.fst)
    (fun _ => h.valid _) (fun z => h.eligible _ _ z.2.property)

def length (h : Row n x q s l) :
    Work n x (fun i => (l i).length) (fun i => (l i).length) :=
  h.get.before ((Work.length _).budget ((Within.refl _ _).add ((Poly.const 1).within _)))

end Row
end MSSC.Heavy
