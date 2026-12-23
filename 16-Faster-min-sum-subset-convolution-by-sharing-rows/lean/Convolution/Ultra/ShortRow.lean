module

public import Convolution.Ultra.FormCode

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! No full-width arithmetic occurs in these programs. They read
the previously reduced tables and the current lists of cuts. -/

namespace MSSC.Ultra

open Heavy Wide

structure Strip {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (s : I → Mask) (l : I → List Item) where
  get : Known n x l
  cache : Fast n x (fun i => (q i).entry 3)
  valid : ∀ i, s i ∈ cube (q i).n
  pos : ∀ i, 0 < (l i).length
  eligible : ∀ i a, a ∈ l i → Eligible (s i) a

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item} {a : I → Item}

def rem3 (h : Fast n x (fun i => (q i).entry 3)) (ha : Known n x a)
    (hs : ∀ i, s i ∈ cube (q i).n) (hv : ∀ i, Eligible (s i) (a i)) :
    Known n x (fun i => (q i).val (a i) % 3) := by
  have hp := Known.nat (n:=n) x 3
  have e (i : I) : 0 < ((3:Nat):Int) := by decide
  have u := remainder h.fst ha.fst (fun i => (sides (hs i) (hv i)).1) hp e
  have v := remainder h.snd.fst ha.snd.fst (fun i => (sides (hs i) (hv i)).2) hp e
  have t : Known n x (fun i => (2:Int)^(q i).w % 3) :=
    h.snd.snd.see (hp.small.cast.imod _ e)
  exact (((u.iadd v).iadd (ha.snd.snd.imul t)).imod hp.cast e).change fun _ => residue_identity ..

theorem guess_mod (u v : Int) : (u%3 - v%3 + 1)%3 = (u-v+1)%3 := by
  rw [Int.add_emod,Int.add_emod (u-v),Int.sub_emod,Int.sub_emod u v]
  simp only [Int.emod_emod]

namespace Strip

def first (h : Strip n x q s l) : Known n x (fun i => (l i).headD blank) :=
  h.get.head (equationDefault _).fst

def prediction (h : Strip n x q s l) :
    Known (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => guess (q p.1) ((l p.1).headD blank) p.2.val) := by
  have u := rem3 (h.cache.member l) (ShortRows.arg h.get.small.items x)
    (s:=fun p => s p.1) (fun _ => h.valid _) (fun p => h.eligible _ _ p.2.property)
  have v := (rem3 h.cache h.first h.valid (fun i => h.eligible _ _ (head_in (h.pos i)))).member l
  apply ((((u.isub v).iadd (.int _ 1)).imod (.int _ 3) (by intro; decide)).isub (.int _ 1)).change
  intro i
  rw [guess_mod]
  rfl

def equations (h : Strip n x q s l) :
    Known n x (fun i => line (q i) (l i)) :=
  h.get.map (f:=fun i a => (a,(l i).headD blank,guess (q i) ((l i).headD blank) a))
    ((ShortRows.arg h.get.small.items x).pair ((h.first.member l).pair h.prediction))

def minimum (h : Strip n x q s l) : Known n x (fun i => offsets (q i) (l i)) := by
  have a := h.get.map (f:=fun i => guess (q i) ((l i).headD blank)) h.prediction
  have u := a.small.length
  refine ⟨scan (k:=fun _ => 1) (b:=fun _ => 1) a.fast u.small ?_ ?_
    (.refl _ _) (u.within _) ((u.mul (.const 1)).within _),Small.int ((Small.const 1).le ?_)⟩
  · intro i; rw [List.length_map]; exact h.pos i
  · intro i z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.le_trans (guess_le ..) (by decide)
  · intro i
    obtain ⟨a,_,e⟩ := (attained (q i) (h.pos i)).1
    rw [← e]
    exact guess_le ..

end Strip
end MSSC.Ultra
