module

public import Diameter.Tournament

@[expose] public section

/-!
# Local relaxation and the tournament invariant

Each handle offers the best of an arbitrary collection of relaxations.
A replacement only has to re-establish this property at its own leaf.
All bids in the tournament are genuine relaxations.
-/

namespace Diameter

namespace Bid

variable {X : Type} {p : Bid → Prop} {a : Option Bid}

theorem Best.present {x : Bid} (b : Best p (some x)) : p x := b.real _ rfl

theorem Best.le {x y : Bid} (b : Best p (some x)) (h : p y) : x ≤ y := by
  obtain ⟨z,e,l⟩ := b.low _ h
  cases e
  exact l

theorem Best.nothing (b : Best p none) (x : Bid) (h : p x) : False := by
  obtain ⟨_,e,_⟩ := b.low x h
  contradiction

theorem Best.translate (b : Best p a) (t : Int) :
    Best (fun y => ∃ x, p x ∧ y = shift t x) (a.map (shift t)) where
  real y e := by
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨x,b.real _ h,rfl⟩
  low y h := by
    obtain ⟨x,h,rfl⟩ := h
    obtain ⟨z,g,c⟩ := b.low _ h
    exact ⟨_,by rw [g]; rfl,shift_le t c⟩

def scan (g : X → Meter (Option Bid)) : List X → Meter (Option Bid)
  | [] => ⟨none,1⟩
  | x::xs =>
    let a := g x
    let b := scan g xs
    ⟨combine a.out b.out,a.work+b.work+2⟩

theorem scan_spec {xs : List X} {f : X → Meter (Option Bid)}
    {q : X → Bid → Prop} {c : Nat}
    (v : ∀ x ∈ xs, Best (q x) (f x).out ∧ (f x).work ≤ c) :
    Best (fun y => ∃ x ∈ xs, q x y) (scan f xs).out ∧
      (scan f xs).work ≤ 1+(c+2)*xs.length := by
  induction xs with
  | nil => exact ⟨absent.change (by simp),by simp [scan]⟩
  | cons x xs ih =>
    obtain ⟨a,u⟩ := v x (by simp)
    obtain ⟨b,w⟩ := ih (fun y h => v y (List.mem_cons_of_mem _ h))
    rw [scan,List.length_cons,Nat.mul_succ]
    exact ⟨(a.merge b).change (by simp),by dsimp only; omega⟩

end Bid

namespace Tour

variable {p q : Nat → Bid → Prop} {h i : Nat} {t : Tour} {a : Option Bid}

structure Serves (h : Nat) (p : Nat → Bid → Prop) (t : Tour) : Prop where
  ok : Valid h t
  inside : ∀ j x, p j x → j < 2^h
  offer : ∀ j, j < 2^h → Bid.Best (p j) (get h j t)

theorem start (h : Nat) : Serves h (fun _ _ => False) .empty where
  ok := init h
  inside _ _ b := b.elim
  offer j _ := by rw [vacant]; exact Bid.absent

theorem Serves.change (s : Serves h p t) (eq : ∀ j x, p j x ↔ q j x) : Serves h q t where
  ok := s.ok
  inside j x b := s.inside _ _ ((eq j x).mpr b)
  offer j hj := (s.offer _ hj).change (eq j)

theorem Serves.update (s : Serves h p t) (hi : i < 2^h) (b : Bid.Best (q i) a)
    (elsewhere : ∀ j, j ≠ i → ∀ x, p j x ↔ q j x) : Serves h q (put a h i t).out where
  ok := s.ok.put_ok _ _
  inside j x h := by
    by_cases e : j = i
    · exact e ▸ hi
    exact s.inside _ _ ((elsewhere _ e x).mpr h)
  offer j hj := by
    rw [get_put hi hj]
    split
    next e => subst j; exact b
    next e => exact (s.offer _ hj).change (elsewhere _ e)

theorem Serves.best (s : Serves h p t) : Bid.Best (fun x => ∃ i, p i x) t.first where
  real x e := by
    obtain ⟨i,hi,v⟩ := s.ok.best.real _ e
    exact ⟨i,(s.offer _ hi).real _ v⟩
  low x b := by
    obtain ⟨i,w⟩ := b
    have hi := s.inside _ _ w
    obtain ⟨y,t,le⟩ := (s.offer _ hi).low x w
    obtain ⟨z,e,l⟩ := s.ok.best.low _ ⟨i,hi,t⟩
    exact ⟨z,e,Bid.trans l le⟩

end Tour
end Diameter
