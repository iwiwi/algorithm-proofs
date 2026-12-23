module

public import Convolution.Heavy.Lock

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Exact tests for the five allowed offsets from a target. The
executable expressions use only the precomputed short residues. -/

namespace MSSC.Heavy

structure Tests {A I : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (s : I → Mask) (l : I → List Item) (z : I → Table) where
  row : Row n x q s l
  get : Fast n x (fun i => (q i).reduced (z i))
  small : Small n (locked q z)
  bound : ∀ i, Bounded (q i) (z i)

namespace Tests
variable {A B I : Type} [Model A] [Model B] {n : I → Nat} {x : I → A} {q : I → Digit}
    {s : I → Mask} {a : I → Item} {l : I → List Item} {z : I → Table}

def member (h : Tests n x q s l z) (v : I → List B) :
    Tests (fun p : AtList v => n p.1) (fun p => (x p.1,p.2.val)) (fun p => q p.1)
      (fun p => s p.1) (fun p => l p.1) (fun p => z p.1) :=
  ⟨h.row.member v,h.get.member v,h.small.reindex Sigma.fst,fun _ => h.bound _⟩

def read (h : Tests n x q s l z) (ha : Known n x a) (hm : ∀ i, a i ∈ l i) :
    Known n x (fun i => (q i).val (a i) % (locked q z i:Int)) := by
  have e (i) : 0 < (locked q z i:Int) :=
    Int.natCast_pos.mpr (Chunks.Data.positive ..)
  have p := h.get.fst.see h.small
  have hv := h.get.snd.fst
  have u (i) := sides (h.row.valid i) (h.row.eligible i _ (hm i))
  have r := remainder hv.fst ha.fst (fun i => (u i).1) p e
  have t := remainder hv.snd.fst ha.snd.fst (fun i => (u i).2) p e
  have b : Known n x (fun i => (2:Int)^(q i).w % (locked q z i:Int)) :=
    hv.snd.snd.see (p.small.cast.imod _ e)
  exact (((r.iadd t).iadd (ha.snd.snd.imul b)).imod p.cast e).change fun _ => residue_identity ..

def test (h : Tests n x q s l z) (ha : Known n x a) (hm : ∀ i, a i ∈ l i)
    (d : Int) (hd : d ∈ shifts) :
    Fast n x (fun i => decide ((q i).val (a i) = z i (s i) + d)) := by
  have e (i) : 0 < (locked q z i:Int) :=
    Int.natCast_pos.mpr (Chunks.Data.positive ..)
  have p := h.get.fst.see h.small
  have key := h.row.key.see ((ShortRows.cube h.row.data.poly).at_mem h.row.valid)
  have r := remainder h.get.snd.snd key h.row.valid p e
  have t : Known n x (fun i => (z i (s i)+d) % (locked q z i:Int)) := by
    apply (((r.iadd (.int _ d)).imod p.cast e)).change
    exact fun i => (show ∀ a b p : Int, (a%p+b)%p=(a+b)%p from by
      intro a b p; rw [Int.add_emod,Int.add_emod a b,Int.emod_emod]) (z i (s i)) d (locked q z i:Int)
  apply ((h.read ha hm).eq t).change
  intro i
  exact decide_eq_decide.mpr ((h.bound i).certify (h.row.valid i) (h.row.eligible i _ (hm i)) hd)

theorem near_eq (a b : Int) : near a b =
    (decide (a=b+(-2)) || decide (a=b+(-1)) || decide (a=b+0) ||
     decide (a=b+1) || decide (a=b+2)) := by
  apply Bool.eq_iff_iff.mpr
  rw [near_iff]
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

def closeTest (h : Tests n x q s l z) (ha : Known n x a) (hm : ∀ i, a i ∈ l i) :
    Fast n x (fun i => near ((q i).val (a i)) (z i (s i))) := by
  have t := h.test ha hm
  exact (((((t (-2) (by decide)).or (t (-1) (by decide))).or (t 0 (by decide))).or
    (t 1 (by decide))).or (t 2 (by decide))).change fun _ => (near_eq ..).symm

end Tests
end MSSC.Heavy
