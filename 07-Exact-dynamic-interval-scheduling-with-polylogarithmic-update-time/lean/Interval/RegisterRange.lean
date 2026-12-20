module

public import Interval.CounterRun

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

/-- One operation uses a fixed maximum and shift bound. The side
counter of an intermediate cut may be incremented by a step, so it
uses a separate bound indexed by the number of steps already taken. -/
structure Scale where
  n : Nat
  bits : Nat
  cap : Nat
  room : 16*(n+1) ≤ cap
  bitcount : bits + 1 ≤ cap
  pow : 2 ^ bits ≤ cap
  budget : 1+14000000000000*n ≤ cap

def Param (u : Scale) (w : Params) := w.n = u.n ∧ w.w ≤ u.bits

structure ArrayFit (u : Scale) (h : Heap τ) : Prop where
  clean : Phys.Clean (boundFor u.n) h
  limit : 2*h.length + 16 ≤ u.cap

structure BanksFit (u : Scale) (q : Banks τ) : Prop where
  good : Good (boundFor u.n) q
  max : 2*q.count + 16 ≤ u.cap

variable {u : Scale} {q : Banks τ} {h : Heap τ} {d f m k : Nat}

theorem Scale.lit (u : Scale) : 16 ≤ u.cap := by have := u.room; omega
theorem Scale.keys (u : Scale) : u.n ≤ u.cap := by have := u.room; omega
theorem Scale.data (u : Scale) : boundFor u.n ≤ u.cap := by
  have := u.room; unfold boundFor; omega

theorem BanksFit.sees (ok : BanksFit u q) (p : Sees q h) : ArrayFit u h := by
  obtain ⟨c,l⟩ := ok.good.seen p
  exact ⟨c,by have := ok.max; omega⟩

theorem BanksFit.hot (ok : BanksFit u q) (p : h = q.live) : ArrayFit u h :=
  ok.sees (Storage.seeing p)

theorem ArrayFit.enough (ok : ArrayFit u h) : h.length+1 ≤ u.cap := by
  have := ok.limit; omega

def Pos (d : Nat) : Point τ → Prop
  | .bot => True
  | .atKey _ a => a ≤ d

structure Val (m d : Nat) (v : Value τ) : Prop where
  count : v.count ≤ m
  last : Pos d v.last

def Label (m d : Nat) : Tag τ → Prop
  | some v => Val m d v
  | none => True

def Pointer (m d : Nat) : Ptr τ → Prop
  | .nil => True
  | .addr i => i ≤ m
  | .flat v => Label m d v
  | .hit x y => Pos d x ∧ Pos d y
  | .localJob i => i.key ≤ m

def May (d : Nat) : Option (Point τ) → Prop
  | none => True
  | some x => Pos d x

variable {a b : Point τ} {p : Ptr τ} {r s : Tag τ} {v : Value τ}

theorem pos_side (low : 2 ≤ d) (good : Width.Side a) : Pos d a := by
  cases a <;> simp only [Width.Side,Pos] at * <;> omega

theorem pos_bot (d : Nat) : Pos d (.bot : Point τ) := trivial

theorem center (low : 2 ≤ d) (x : τ.T) : Pos d (Point.center (τ:=τ) x) :=
  show 1 ≤ d by omega

theorem prev (aok : Pos d a) : Pos d a.prev := by
  cases a <;> simp only [Pos,Point.prev] at * <;> omega

theorem later_fit (aok : Pos d a) (bok : Pos d b) : Pos d (Live.later a b) := by
  unfold Live.later; split <;> assumption

theorem cross (v : Value τ) (ok : Pos d a) : Pos (d+1) (Tick.crossPoint v a) := by
  cases a <;> unfold Tick.crossPoint <;> split <;>
    simp only [Pos,Point.next] at * <;> omega

theorem Val.up (a : Val k d v) (le : k ≤ m) : Val m d v :=
  ⟨Nat.le_trans a.count le,a.last⟩

theorem Val.plus {x : Value τ} (a : Val m d v) (b : Val m d x) :
    Val (2*m) d (v.add x.count) :=
  ⟨by have := a.count; have := b.count; simp only [Value.add]; omega,a.last⟩

theorem Label.up (a : Label k d r) (le : k ≤ m) : Label m d r := by
  cases r with
  | none => trivial
  | some v => exact Val.up (v:=v) a le

theorem Label.pick (a : Label m d r) (b : Label m d s) :
    Label m d (Rope.pick r s) := by
  cases r <;> cases s <;> first | exact a | exact b

theorem Label.get (a : Label m d r) (p : Pos d b) :
    Val m d (r.getD ⟨0,b⟩) := by
  cases r with
  | none => exact ⟨Nat.zero_le _,p⟩
  | some => exact a

theorem Pointer.up (a : Pointer k d p) (le : k ≤ m) : Pointer m d p := by
  cases p with
  | nil | hit => exact a
  | addr | localJob => exact Nat.le_trans a le
  | flat v => exact Label.up (r:=v) a le

theorem Pointer.wide (a : Pointer k d p) : Pointer (2*k) d p := a.up (by omega)

theorem mark (low : 2 ≤ d) (le : k ≤ m) (a : Width.Mark k r) : Label m d r := by
  cases r with
  | none => trivial
  | some v =>
    change Width.Stored k v at a
    exact ⟨Nat.le_trans a.count le,pos_side low a.last.side⟩

theorem ptr {i : Nat} (low : 2 ≤ d) (le : k ≤ m) (a : Phys.Atom k p)
    (prior : p.prior i) (fit : i ≤ m) : Pointer m d p := by
  cases p with
  | nil => trivial
  | addr j => exact Nat.le_trans (Nat.le_of_lt prior) fit
  | flat v => exact mark (r:=v) low le a
  | hit x y => exact ⟨pos_side low a.1,pos_side low (Width.Center.side a.2)⟩
  | localJob => exact Nat.le_trans (Nat.le_of_lt a) le

end Registers
end Engine
end Interval.Live
