module

public import Diameter.Cofacial
public import Diameter.Streams

@[expose] public section

/-!
# Concatenating the layer schedules

Each layer has m ordered roots. Each query may use a different
layer for each root, even inside a single three-color test.
-/

namespace Diameter.Layers

open Planar.QCircuit TimeLine

variable {V D F X : Type} {A : Layout V D} {face : D → F} {n h f k m r i j : Nat}
  {L : A.Listing face m}

def move (offset : Nat) (s : Span X) : Span X :=
  ⟨offset+s.start,offset+s.stop,s.data⟩

theorem move_now (a t : Nat) (xs : List (Span X)) :
    now t (xs.map (move a)) = if a ≤ t then now (t-a) xs else [] := by
  induction xs with
  | nil => simp [now]
  | cons s xs ih =>
    rw [List.map_cons,now_cons,ih,now_cons]
    unfold move
    dsimp only
    split <;> split <;> try split
    all_goals first | rfl | omega

def concat (m : Nat) (jobs : Nat → Trees.Parents V D) : List Nat → Meter (Trees.Parents V D)
  | [] => ⟨[],1⟩
  | j::js =>
    let next := concat m jobs js
    let xs := jobs j
    ⟨xs.map (move (j*m)) ++ next.out,next.work+4+5*xs.length⟩

variable {jobs : Nat → Trees.Parents V D}

theorem concat_size {xs : List Nat} {b : Nat} (small : ∀ j ∈ xs, (jobs j).length ≤ b)
    (m : Nat) :
    let z := concat m jobs xs
    z.out.length ≤ xs.length*b ∧ z.work ≤ 1+xs.length*(4+5*b) := by
  induction xs with
  | nil => simp [concat]
  | cons x xs ih =>
    obtain ⟨le,w⟩ := ih (fun _ u => small _ (.tail _ u))
    have := small x (.head _)
    simp only [concat,List.length_cons,List.length_append,List.length_map,Nat.succ_mul xs.length]
    constructor <;> omega

theorem away (small : i < m) (ne : j ≠ r) (xs : List (Span X))
    (idle : ∀ t, m ≤ t → now t xs = []) :
    now (j*m+i) (xs.map (move (r*m))) = [] := by
  rw [move_now]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at this
    rw [ite_eq_right (by omega)]
  have := Nat.mul_le_mul_right m gt
  rw [Nat.succ_mul] at this
  rw [ite_eq_left (by omega)]
  exact idle _ (by omega)

theorem concatenated {xs : List Nat} (small : i < m) (nd : xs.Nodup)
    (idle : ∀ a ∈ xs, ∀ t, m ≤ t → now t (jobs a) = []) (j : Nat) :
    now (j*m+i) (concat m jobs xs).out = if j ∈ xs then now i (jobs j) else [] := by
  induction xs with
  | nil => simp [concat,now]
  | cons a xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp nd
    rw [concat,Multiple.now_append,ih rest (fun a h => idle _ (.tail _ h))]
    by_cases eq : j = a
    · subst j
      rw [move_now,ite_eq_left (by omega),Nat.add_sub_cancel_left]
      simp [ne]
    rw [away small eq _ (idle _ (.head _))]
    simp [eq]

abbrev Data (V D : Type) := Array (Multiple.Index V D)

instance : Inhabited (Multiple.Index V D) :=
  ⟨⟨[],fun _ _ => Meter.unit 0⟩⟩

def table (t : Data V D) (j : Nat) := (Meter.read t j).out

def records (t : Data V D) (j : Nat) := (table t j).changes

def pack (m r : Nat) (t : Data V D) := concat m (records t) (List.range r)

def overhead (h m r k : Nat) := 1+r*(6+5*Cofacial.limit h m k)

variable {scene : Nat → D → Int} {t : Data V D} {s : Nat → V}

structure Valid (A : Layout V D) (scene : Nat → D → Int) (s : Nat → V) (h m r k : Nat)
    (t : Data V D) : Prop where
  correct : ∀ j, j < r → Cofacial.Correct A (scene j) m s k (table t j)
  size : ∀ j, j < r → (records t j).length ≤ Cofacial.limit h m k

theorem Valid.packed (q : Valid A scene s h m r k t) :
    (pack m r t).out.length ≤ r*Cofacial.limit h m k ∧
    (pack m r t).work ≤ overhead h m r k := by
  have z := concat_size (jobs:=records t) (xs:=List.range r)
    (fun a ha => q.size a (List.mem_range.mp ha)) m
  rw [List.length_range] at z
  refine ⟨z.1,Nat.le_trans z.2 (Nat.add_le_add_left (Nat.mul_le_mul_left r ?_) _)⟩
  omega

theorem Valid.read (q : Valid A scene s h m r k t) (row : j < r) (col : i < m) :
    ∃ a : A.Tree, a.root = s i ∧ Trees.Scheduled a (pack m r t).out (j*m+i) ∧
    RootMetric a (scene j) (fun x => ((table t j).query i x).out) := by
  obtain ⟨a,root,sched,c⟩ := (q.correct j row).trees _ col
  have clear (u : Nat) (hu : u ∈ List.range r) := (q.correct u (List.mem_range.mp hu)).unused
  have eq := concatenated (jobs:=records t) col List.nodup_range clear j
  rw [ite_eq_left (List.mem_range.mpr row)] at eq
  refine ⟨a,root,?_,c⟩
  unfold Trees.Scheduled pack
  rw [eq]; exact sched

variable [DecidableEq D] [Inhabited V] [Inhabited D]

def index (A : Layout V D) (I : Index V n) (J : Index D h) (scene : Nat → D → Int)
    (first : D) (sites : Fin m → D) (r k : Nat) : Meter (Data V D) :=
  Meter.tabulate r (fun j => Cofacial.build A I J (scene j) first sites k)

theorem index_spec (S : A.Sphere face n h f) (L : A.Listing face m)
    (ok : ∀ j, j < r → ∀ e, 0 ≤ scene j e) (count : 0 < m)
    (cap : n+m ≤ 2^k) (room : h+m*2 < 2^k) :
    let z := index A S.vertices S.darts scene L.first (Attach.select L) r k
    Valid A scene L.point h m r k z.out ∧ z.work ≤ 1+(Cofacial.fee n h m k+3)*r := by
  have q (j : Nat) (hj : j < r) := Cofacial.build_spec S L (ok j hj) count cap room
  refine ⟨⟨?_,?_⟩,Meter.tabulate_work (fun j hj => (q j hj).2.2)⟩
  · intro j hj
    rw [table,index,Meter.tabulate_read hj]
    exact (q j hj).1
  intro j hj
  rw [records,table,index,Meter.tabulate_read hj]
  exact (q j hj).2.1

end Diameter.Layers
