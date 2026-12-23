module

public import Diameter.Turns

@[expose] public section

/-!
# Classifying heavy and exceptional rows on an anchor

The count table is built in a single pass over the targets. The
monotonicity tests only see the explicit representatives. A conflict
removes the affected rows, leaving all other heavy rows in place.
-/

namespace Diameter.Cuts

open Planar.QCircuit Planar.Credit Names Meter

variable {X : Type} {b m n k D : Nat} {c : Cuts b m} {f : X → Fin b → Int}
  {s : Sheet X} {i : Fin m} {I : Index X n}

def freq (s : Sheet X) (I : Index X n) :=
  Buckets.build I (fun x => (s.code x).tag) (fun _ => 1) s.count

def bad (len D : Nat) (s : Sheet X) (t : Array Nat) (a : Nat) :=
  (List.range s.count).any fun b =>
    decide (D ≤ (read t b).out) && turns len s a b

def classify (I : Index X n) (s : Sheet X) (len D : Nat) : Meter (X → Bool) :=
  let q := freq s I
  let e := ((List.range s.count).map (bad len D s q.out)).toArray
  let keep (x : X) := !(read e (s.code x).tag).out && decide (D ≤ (read q.out (s.code x).tag).out)
  ⟨keep, q.work + 5 + s.count*(5+s.count*(16+len*(8+len*40)))⟩

def classCost (n R len k : Nat) := Buckets.fee n R k+5+R*(5+R*(16+len*(8+len*40)))

noncomputable def conflicts (I : Index X n) (f : X → Fin b → Int) (J : Segment) (x : X) :=
  total (fun y => mark (J.Turns (diff (lifted f) x y))) I.list

noncomputable def affected (I : Index X n) (f : X → Fin b → Int) (D : Nat) (J : Segment) :=
  total (fun x => mark (D ≤ conflicts I f J x)) I.list

theorem bad_iff (s : Sheet X) (t : Array Nat) (len D a : Nat) :
    bad len D s t a = true ↔
      ∃ y, y < s.count ∧ D ≤ (read t y).out ∧ turns len s a y = true := by
  simp [bad,Bool.and_eq_true]

variable (h : s.Right (c.len i) (row c f i)) (I : Index X n) (D : Nat)
include h

theorem freq_correct (cap : s.count ≤ 2^k) :
    (∀ y, y < s.count → (read (freq s I).out y).out = I.count (fun x => (s.code x).tag = y)) ∧
    (freq s I).work ≤ Buckets.fee n s.count k :=
  Buckets.build_spec I h.mem (fun _ => 1) cap

theorem freq_at (cap : s.count ≤ 2^k) (x : X) :
    (read (freq s I).out (s.code x).tag).out =
      total (fun y => mark (SameType (c.absolute i) (lifted f) x y)) I.list := by
  classical
  rw [(freq_correct h I cap).1 _ (h.mem x)]
  apply total_congr
  intro y _
  unfold mark
  by_cases eq : (s.code y).tag = (s.code x).tag
  · rw [ite_eq_left eq,ite_eq_left ((same_type h _ _).mp eq)]
  rw [ite_eq_right eq,ite_eq_right (fun e => eq ((same_type h _ _).mpr e))]

theorem classify_iff (x : X) :
    (classify I s (c.len i) D).out x = true ↔
      bad (c.len i) D s (freq s I).out (s.code x).tag = false ∧
      D ≤ (read (freq s I).out (s.code x).tag).out := by
  simp [classify,Meter.read,h.mem x]
  intro _; exact decide_eq_true_iff

theorem detected (cap : s.count ≤ 2^k) {x : X}
    (e : bad (c.len i) D s (freq s I).out (s.code x).tag) :
    D ≤ conflicts I f (c.absolute i) x := by
  obtain ⟨z,q,v,t⟩ := (bad_iff ..).mp e
  obtain ⟨y,rfl⟩ := h.repTag q
  rw [freq_at h I cap] at v
  have turn := absolute_turn ((turns_iff h x y).mp t)
  apply Nat.le_trans v
  apply total_le
  exact fun _ _ => mark_le (turn_type turn (fun _ _ => rfl))

theorem sorted_heavy {x y : X} (hx : (classify I s (c.len i) D).out x)
    (hy : (classify I s (c.len i) D).out y) (ord : c.order i f x y) :
    Window.Ordered (row c f i) (c.segment i) x y := by
  rw [classify_iff h] at hx hy
  apply Window.heavy_order
  · intro bad
    exact Bool.noConfusion (hx.1.symm.trans ((bad_iff ..).mpr
      ⟨_,h.mem y,hy.2,(turns_iff h _ _).mpr bad⟩))
  simp only [Window.endpoint,segment,row,c.endSite,c.col_first]
  exact ord.elim Int.le_of_lt (fun u => Int.le_of_eq u.1)

theorem classify_cost (cap : s.count ≤ 2^k) :
    (classify I s (c.len i) D).work ≤ classCost n s.count (c.len i) k :=
  Nat.add_le_add_right (Nat.add_le_add_right (freq_correct h I cap).2 _) _

end Diameter.Cuts
