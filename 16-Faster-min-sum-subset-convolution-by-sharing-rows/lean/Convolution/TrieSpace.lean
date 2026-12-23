module

public import Convolution.Accumulator
public import Convolution.Allocation

@[expose] public section
set_option autoImplicit false

/-! Storage used by the path-copying implementation, with no recycling. -/

namespace MSSC.Datum

def records (l : List Datum) := l.map fun p => (p.fst.path [],p.snd.integer)

theorem records_max (l : List Datum) : maxInput (records l) = maxBits l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [maxInput,records,maxBits,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]

theorem signed_label (l : List Datum) (k : List Bool) :
    find (.signed 0) k (l.foldr (insert true) .nil) = .signed (scatter (records l) k) := by
  induction l with
  | nil => rw [List.foldr_nil,find_empty]; rfl
  | cons x l ih =>
    simp only [List.foldr_cons,insert,↓reduceIte,find_put]
    rw [scatter_apply,records] at ih
    rw [scatter_apply,records,List.map_cons,total_cons]
    split
    next h =>
      rw [← h,ih]
      simp [integer]
    next h => rw [ih]; simp [Ne.symm h]

theorem update_bits (p : Datum) (l : List Datum) :
    bits (p.snd.integer +
      (find (.signed 0) (p.fst.path []) (l.foldr (insert true) .nil)).integer).natAbs ≤
      maxBits (p::l) + bits (p::l).length := by
  have e := accumulator_bits (p.fst.path []) (records (p::l)) (records (p::l))
    (fun _ h => h) (Nat.le_refl _)
  rw [records_max,scatter_apply] at e
  rw [signed_label,integer,scatter_apply]
  simpa only [records,List.length_map,List.length_cons,List.map_cons,total_cons,↓reduceIte] using e

def allowance (add : Bool) (b : Nat) (p : Datum) :=
  if add then p.fst.width+b else p.fst.width+1

theorem insert_space (a : Bool) (x p : Datum) (l : List Datum) (b : Nat)
    (hp : Reach x p) (ho : Reach x (l.foldr (insert a) .nil))
    (h : maxBits (p::l) + bits (p::l).length ≤ b) :
    Allocate x (insert a p (l.foldr (insert a) .nil)) (8 * allowance a b p - 1) := by
  have hlen := path_length p.fst []
  simp only [List.length_nil,Nat.add_zero] at hlen
  cases a
  · have hv := Allocate.cons (Allocate.reuse hp.snd)
      (Allocate.reuse (ho.find .nil (p.fst.path [])))
    exact (Allocate.path ho .nil hv (p.fst.path [])).pad (by simp [allowance]; omega)
  · let sum := p.snd.integer +
      (find (.signed 0) (p.fst.path []) (l.foldr (insert true) .nil)).integer
    have hv : bits sum.natAbs ≤ b := Nat.le_trans (update_bits _ _) h
    have hb : 2 ≤ b := Nat.le_trans (by unfold bits; omega) h
    exact (Allocate.path ho .zero (.signed sum) (p.fst.path [])).pad
      (by change bits sum.natAbs+1+_+1 ≤ 8*(p.fst.width+b)-1; omega)

theorem grow_space (a : Bool) (x : Datum) (l : List Datum) (b : Nat)
    (hx : ∀ p ∈ l, Reach x p) (h : maxBits l + bits l.length ≤ b) :
    Allocate x (l.foldr (insert a) .nil) (8 * mass l (allowance a b)) := by
  induction l with
  | nil => exact (.reuse .nil : Allocate x _ _).pad (Nat.zero_le _)
  | cons p l ih =>
    have hl : maxBits l + bits l.length ≤ b :=
      Nat.le_trans (Nat.add_le_add (Nat.le_max_right _ _) (bits_mono (Nat.le_succ _))) h
    have hz := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hl
    let t := Datum.pair x (l.foldr (insert a) .nil)
    have hv : Reach t p := Reach.trans (Reach.fst .self) (hx _ (by simp))
    have hu : Reach t (l.foldr (insert a) .nil) := Reach.snd .self
    have hr := insert_space a t p l b hv hu h
    have he : 0 < allowance a b p := by
      have : b ≥ 2 := Nat.le_trans (by unfold bits; omega) h
      unfold allowance
      split <;> omega
    exact ((Allocate.pair (.reuse .self) hz).chain hr).pad (by rw [mass_cons]; omega)

theorem build_space (a : Bool) (x : Datum) :
    Allocate x (build a x.items)
      (8 * mass x.items (allowance a (maxBits x.items+bits x.items.length)) + 1) := by
  have h := grow_space a x x.items _ (fun _ g => Reach.self.member g) (Nat.le_refl _)
  have hd : Reach x (if a then signed 0 else nil) := by cases a; exact .nil; exact .zero
  exact (Allocate.pair (.reuse hd) h).pad (by omega)

end MSSC.Datum
