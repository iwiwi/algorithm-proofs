module

public import Convolution.Flow.Emits

@[expose] public section
set_option autoImplicit false

/-! Uniform producer schedules. The first allowance is for all work.
The second bounds the local storage, excluding the receiving trie. -/

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C]
    {n a b c d s t : I → Nat} {x : I → A} {y : I → B} {xs : I → List B} {l : I → List C}

structure Feeds (n : I → Nat) (x : I → A) (l : I → List C) (b s : I → Nat) where
  producer : Producer
  count : Within n (fun i => (l i).length) b
  realized : ∃ e r : Nat, ∀ i, Emits producer (x i) (l i)
    ((n i+2)^e * (b i+1)) ((n i+2)^r * (s i+1))

namespace Feeds

theorem bound_of_run (p : Producer) (h : ∀ i, Emits p (x i) (l i) (a i) (c i))
    (ht : Within n a b) (hs : Within n c s) : ∃ e r : Nat, ∀ i, Emits p (x i) (l i)
    ((n i+2)^e * (b i+1)) ((n i+2)^r * (s i+1)) := by
  obtain ⟨e,hb⟩ := ht
  obtain ⟨r,hs⟩ := hs
  exact ⟨e,r,fun i => (h i).pad (hb i) (hs i)⟩

def budget (h : Feeds n x l a c) (ht : Within n a b) (hs : Within n c s) :
    Feeds n x l b s := by
  refine ⟨h.producer,h.count.trans ht,?_⟩
  obtain ⟨e,r,g⟩ := h.realized
  exact bound_of_run _ g (Within.trans ⟨e,fun _ => Nat.le_refl _⟩ ht)
    (Within.trans ⟨r,fun _ => Nat.le_refl _⟩ hs)

def change (h : Feeds n x l b s) {l' : I → List C} (e : ∀ i, l i = l' i) :
    Feeds n x l' b s := funext e ▸ h

def send (h : Batch n x l b) : Feeds n x l b b := by
  refine ⟨.send h.code.program,h.count,?_⟩
  obtain ⟨e,g⟩ := h.code.realized
  have hu : Within n (fun i => (n i+2)^e * (b i+1)) b := ⟨e,fun _ => Nat.le_refl _⟩
  exact bound_of_run _ (fun i => .send (g i)) (hu.plus h.count) (hu.plus h.count)

def prep (hy : Work n x y a) (h : Feeds n y l b s) (ht : Within n a b) (hs : Within n a s) :
    Feeds n x l b s := by
  refine ⟨.prep hy.program h.producer,h.count,?_⟩
  obtain ⟨d,f⟩ := hy.realized
  obtain ⟨e,r,g⟩ := h.realized
  have hu : Within n (fun i => (n i+2)^d * (a i+1)) a := ⟨d,fun _ => Nat.le_refl _⟩
  exact bound_of_run _ (fun i => .prep (f i) (g i))
    ((hu.trans ht).plus ⟨e,fun _ => Nat.le_refl _⟩)
    ((hu.trans hs).plus ⟨r,fun _ => Nat.le_refl _⟩)

def flat {f : I → B → List C} {w : I → B → Nat} (h : Batch n x xs a)
    (hf : Feeds (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val) (fun p => s p.1))
    (ht : Within n a b) (hs : Within n a s)
    (hw : Within n (fun i => mass (xs i) (w i)) b) :
    Feeds n x (fun i => (xs i).flatMap (f i)) b s := by
  have hd : Within n (fun i => mass (xs i) (fun u => w i u + 1)) b := by
    simp only [mass_add, mass_const, Nat.mul_one]
    exact hw.add (h.count.trans ht)
  have he : Within n (fun i => ((xs i).flatMap (f i)).length) b := by
    apply Within.trans _ hd
    obtain ⟨r,hr⟩ := hf.count
    refine ⟨r, fun i => ?_⟩
    dsimp only
    rw [length_bind,Nat.mul_add,← mass_mul_left]
    exact Nat.le_trans (mass_le fun z hz => hr ⟨i,z,hz⟩) (Nat.le_add_right _ _)
  refine prep h.code.keep ⟨.many hf.producer,he,?_⟩ ht hs
  obtain ⟨e,r,hg⟩ := hf.realized
  apply bound_of_run _ (a := fun i =>
    mass (xs i) (fun a => (n i+2)^e * (w i a + 1) + 1) + 1)
    (c := fun i => (n i+2)^r * (s i+1) + (xs i).length + 1)
  · exact fun i => .many (c := fun a => (n i+2)^e * (w i a + 1)) (fun a ha => hg ⟨i,a,ha⟩)
  · apply Within.trans _ hd
    exact .ofFactor ((((Poly.base n).add (.const 2)).pow e).add (.const 1))
      (fun i => Work.list_cost _ (w i) (fun _ => 1) _ (fun _ => Nat.le_refl _))
  · exact Within.plus ⟨r,fun _ => Nat.le_refl _⟩ (h.count.trans hs)

end Feeds
end MSSC
