module

public import Diameter.CompileOptions
public import Diameter.OptionShift

@[expose] public section

/-!
# The first minimum on an interval of an explicit representative

Both offsets are positions relative to the start of the anchor.
-/

namespace Diameter.Minima

open Meter Envelope Names

def first (f : Nat → Int) (lo : Nat) : Nat → Meter (Nat × Int)
  | 0 => ⟨(lo,f lo),12⟩
  | n+1 =>
    let z := first f lo n
    let m := lo+n+1
    let d := f m
    ⟨if d < z.out.2 then (m,d) else z.out,z.work+16⟩

theorem first_spec (f : Nat → Int) (lo n : Nat) :
    let a := first f lo n
    lo ≤ a.out.1 ∧ a.out.1 ≤ lo+n ∧ a.out.2 = f a.out.1 ∧ a.work = 12+16*n ∧
    ∀ j, lo ≤ j → j ≤ lo+n → a.out.2 ≤ f j ∧ (j < a.out.1 → a.out.2 < f j) := by
  induction n with
  | zero =>
    rw [first]
    refine ⟨Nat.le_refl _,Nat.le_refl _,rfl,rfl,?_⟩
    intro j x y
    have := Nat.le_antisymm y x
    change j = lo at this
    subst j
    exact ⟨Int.le_refl _,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ n ih =>
    obtain ⟨l,h,e,w,b⟩ := ih
    rw [first]
    dsimp only
    split
    next u =>
      refine ⟨by omega,by omega,rfl,by omega,?_⟩
      intro j a c
      by_cases r : j ≤ lo+n
      · have := b _ a r;omega
      have : j = lo+n+1 := by omega
      subst j;omega
    next u =>
      refine ⟨l,by omega,e,by omega,?_⟩
      intro j a c
      by_cases r : j ≤ lo+n
      · exact b _ a r
      have : j = lo+n+1 := by omega
      subst j;omega

structure Recipe where
  part : Segment
  weight : Nat → Int

abbrev Matrix := Array (Array (Nat × Int))

variable {X : Type} {m N R d : Nat} {f : X → Nat → Int} {s : Sheet X}
  {q : Nat → Recipe}

def scan (s : Sheet X) (q : Recipe) (j : Nat) :=
  first (fun i => s.value j i+q.weight i) q.part.lo (q.part.hi-q.part.lo)

def table (s : Sheet X) (q : Nat → Recipe) (N : Nat) : Meter Matrix :=
  tabulate N fun i => (tabulate s.count (scan s (q i))).add 12

def cell (a : Matrix) (i j : Nat) := (read (read a i).out j).out
def winner (s : Sheet X) (a : Matrix) (i : Nat) (x : X) := (cell a i (s.code x).tag).1
def value (s : Sheet X) (a : Matrix) (i : Nat) (x : X) :=
  (s.code x).initial + (cell a i (s.code x).tag).2

def fee (N R m : Nat) := 1+(12+(1+(12+16*m+3)*R)+3)*N

theorem table_work (q : Nat → Recipe) (limit : ∀ i, i < N → (q i).part.hi < m)
    (small : s.count ≤ R) : (table s q N).work ≤ fee N R m := by
  apply tabulate_work
  intro i hi
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
  apply tabulate_work
  intro j _
  rw [scan,(first_spec ..).2.2.2.1]
  have := limit i hi
  omega

structure Exact (s : Sheet X) (a : Matrix) (f : X → Nat → Int) (q : Nat → Recipe)
    (i : Nat) : Prop where
  first : ∀ x, Window.First f (q i).weight (q i).part.In x (winner s a i x)
  eq : ∀ x, value s a i x = f x (winner s a i x) + (q i).weight (winner s a i x)

theorem Exact.minimum {a : Matrix} (z : Exact s a f q d) (x : X) :
    MinimumOn (f x) (q d).weight (q d).part.In (value s a d x) :=
  (z.eq x).symm ▸ (z.first x).restrict (z.first x).1 (fun _ => id)

theorem table_spec (p : s.Right m f) (q : Nat → Recipe) (hi : d < N)
    (limit : (q d).part.hi < m) : Exact s (table s q N).out f q d := by
  have h (x : X) :
      let i := winner s (table s q N).out d x
      Window.First f (q d).weight (q d).part.In x i ∧
      value s (table s q N).out d x = f x i + (q d).weight i := by
    simp only [winner,value,cell,table,tabulate_read hi,Meter.add_out,tabulate_read (p.mem x)]
    obtain ⟨l,u,e,_,g⟩ := first_spec (fun j => s.value (s.code x).tag j + (q d).weight j)
      (q d).part.lo ((q d).part.hi-(q d).part.lo)
    rw [Nat.add_sub_of_le (q d).part.order] at u g
    unfold scan
    refine ⟨⟨⟨l,u⟩,?_⟩,?_⟩
    · intro j hj
      obtain ⟨l,r⟩ := g j hj.1 hj.2
      rw [p.read x _ (Nat.lt_of_le_of_lt u limit),p.read x _ (Nat.lt_of_le_of_lt hj.2 limit)]
      omega
    rw [p.read x _ (Nat.lt_of_le_of_lt u limit)]
    omega
  exact ⟨fun x => (h x).1,fun x => (h x).2⟩

end Diameter.Minima
