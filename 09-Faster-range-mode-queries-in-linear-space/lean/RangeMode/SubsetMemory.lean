module

public import RangeMode.SubsetBack

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

namespace Shape

def length (p : Shape) := p.A+p.b
def write (p : Shape) (S : Mask) : Mem :=
  append p.A (fun r => p.desc S r) (fun g => p.start S g)
def code (m : Mem) : Vec := fun r => (m r).toNat
def readLane (p : Shape) (tab : Mem) (v x : Nat) :=
  p.join (v/p.patterns) (p.get tab (v%p.patterns) x)

def forward (p : Shape) (tab m : Mem) (k : Nat) :=
  if k < p.D then
    let x := p.readLane tab (code m (k/p.t)) (k%p.t)
    if x < p.U then x else p.pad+k
  else p.pad

/-- S is computed from two ranks. A raw input access by an arithmetic
product may scan a whole chunk. All inverse lookups are charged for this. -/
def reverse (p : Shape) (tab m : Mem) (S : Mask) (x : Nat) :=
  if x < p.U then
    if S x then
      let y := p.rank S x
      pair p.t ((view m p.A (x/p.n)).toNat + y/p.a) (y%p.a)
    else p.D
  else if p.pad ≤ x ∧ x-p.pad < p.D then
    (if p.forward tab m (x-p.pad) = x then x-p.pad else p.D)
  else p.D

def read (p : Shape) (tab m : Mem) (S : Mask) : Gate.Menu :=
  ⟨p.forward tab m,p.reverse tab m S⟩

def entry (p : Shape) (S : Mask) : Gate.Menu :=
  ⟨fun k => if k < p.D then p.key S k else p.pad,p.back S⟩

theorem code_eq {p : Shape} {m : Mem} {S : Mask} (h : Agrees p.length m (p.write S))
    {r : Nat} (hr : r < p.A) : code m r = p.desc S r :=
  (congrArg Int.toNat (left_part h r hr)).trans (Int.toNat_natCast _)

theorem forward_eq {p : Shape} {m tab : Mem} {S : Mask}
    (ht : Agrees p.tableSize tab p.table) (h : Agrees p.length m (p.write S))
    {k : Nat} (hk : k < p.D) : p.forward tab m k = p.key S k := by
  have ha := (Nat.div_lt_iff_lt_mul p.ht).mpr hk
  rw [forward,ite_eq_left hk,code_eq h ha]
  dsimp only [readLane]
  rw [get_at ht (Nat.mod_lt _ p.pp) (Nat.mod_lt _ p.ht)]
  rfl

theorem read_eq {p : Shape} {m tab : Mem} {S : Mask}
    (ht : Agrees p.tableSize tab p.table) (h : Agrees p.length m (p.write S)) :
    p.read tab m S = p.entry S := by
  unfold read entry
  congr 1
  · funext k
    by_cases hk : k < p.D
    · rw [ite_eq_left hk,forward_eq ht h hk]
    · rw [ite_eq_right hk,forward,ite_eq_right hk]
  · funext x
    unfold reverse back
    by_cases hx : x < p.U
    · have he := right_part h _ ((Nat.div_lt_iff_lt_mul p.np).mpr hx)
      simp only [ite_eq_left hx,he,Int.toNat_natCast,place]
    · rw [ite_eq_right hx,ite_eq_right hx]
      by_cases he : p.pad ≤ x ∧ x-p.pad < p.D
      · rw [ite_eq_left he,ite_eq_left he,forward_eq ht h he.2]
      · rw [ite_eq_right he,ite_eq_right he]

theorem entry_key {p : Shape} (S : Mask) {k : Nat} (hk : k < p.D) :
    (p.entry S).key k = p.key S k := ite_eq_left hk

theorem entry_good {p : Shape} {S : Mask} (h : p.Fits S) {Q : Nat} (hq : p.pad+p.D ≤ Q) :
    Gate.Good p.D Q (p.entry S) := by
  have hh := good h hq
  exact ⟨fun k hk => by rw [entry_key _ hk]; exact hh.bound k hk,
    fun k hk => by rw [entry_key _ hk]; exact hh.left k hk,
    fun k hk hx => by rw [entry_key _ hx]; exact hh.right k hk hx⟩

theorem entry_covers {p : Shape} {S : Mask} {x : Nat}
    (h : p.Fits S) (hx : x < p.U) (hs : S x) : ∃ k < p.D, (p.entry S).key k = x := by
  obtain ⟨k,hk,he⟩ := included h hx hs
  exact ⟨k,hk,(entry_key S hk).trans he⟩

end Shape

end RangeMode.Subset
