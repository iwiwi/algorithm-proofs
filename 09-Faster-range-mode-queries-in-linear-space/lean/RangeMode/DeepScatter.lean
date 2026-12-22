module

public import RangeMode.DeepMod

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- A sparse correction is charged to its unique class, if enabled.
The vector model is indexed scratch storage, updated in place. -/
abbrev Stamp := Nat → Option Nat

def expense (x y : Vec) (c m : Nat) (f : Stamp) (k v : Nat) :=
  bit (spurious (x k) (y k) c m && decide (f k = some v))

def scatter (x y : Vec) (c m : Nat) (f : Stamp) (t r : Nat) (a : Vec) : Nat → Vec
  | 0 => a
  | i+1 =>
    let b := scatter x y c m f t r a i
    let k := pair t r i
    if spurious (x k) (y k) c m then
      match f k with
      | none => b
      | some v => fun j => if v = j then b j+1 else b j
    else b

theorem scatter_spec (x y : Vec) (c m : Nat) (f : Stamp) (t r : Nat) (a : Vec) (n v : Nat) :
    scatter x y c m f t r a n v =
      a v+total n (fun i => expense x y c m f (pair t r i) v) := by
  induction n with
  | zero => simp [scatter,total]
  | succ n ih =>
    rw [scatter,total,← Nat.add_assoc,← ih]
    cases he : spurious (x (pair t r n)) (y (pair t r n)) c m with
    | false => simp [expense,he,bit]
    | true =>
      cases ht : f (pair t r n) with
      | none => simp [expense,he,ht,bit]
      | some u => by_cases hv : u = v <;> simp [expense,he,ht,hv,bit]

def spent (x y : Vec) (c m t r : Nat) :=
  total t (fun a => bit (spurious (x (pair t r a)) (y (pair t r a)) c m))

def debits (x y : Vec) (c m : Nat) (f : Stamp) (d v : Nat) :=
  total d (fun k => expense x y c m f k v)

namespace Sim

def repair (p : Sim) (certs : Mem) (i j c m : Nat) (S x y : Vec)
    (f : Stamp) : Nat → Work Vec
  | 0 => ⟨fun _ => 0,8⟩
  | r+1 =>
    let a := p.repair certs i j c m S x y f r
    if p.clean certs r (S r) i j c then Work.charge 128 a
    else ⟨scatter x y c m f p.t r a.val p.t,a.time+128+4096*p.t⟩

theorem clear_iff {p : Sim} {x y S : Vec} {c m r : Nat}
    (h : p.Modular x y S c m) (hr : r < p.A) :
    TrueOn p.t (S r) c (segment p.t r x) (segment p.t r y) ↔ spent x y c m p.t r = 0 := by
  constructor
  · intro hh
    apply total_eq_zero
    intro a ha
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨hv,hn⟩ := of_decide_eq_true he
    exact hn (hh a ha (by rw [h r hr a ha]; exact decide_eq_true hv))
  · intro hh a ha hs
    rw [h r hr a ha,decide_eq_true_eq] at hs
    by_cases he : x (pair p.t r a)+c = y (pair p.t r a)
    · exact he
    have hu : bit (spurious (x (pair p.t r a)) (y (pair p.t r a)) c m) =
        1 := bit_eq (decide_eq_true ⟨hs,he⟩)
    have hv := one_term ha (fun u => bit (spurious (x (pair p.t r u)) (y (pair p.t r u)) c m))
    unfold spent at hh
    omega

theorem repair_spec {p : Sim} {X : Book} {i j c m n : Nat} {certs : Mem} {S : Vec}
    (hx : ∀ a < p.G, Bounded p.D p.l (X a))
    (hm : Agrees p.certSize certs (p.cert X)) (hi : i < p.G) (hj : j < p.G)
    (hs : ∀ r < p.A, S r < 2^p.t) (hc : p.Modular (X i) (X j) S c m)
    (f : Stamp) (hn : n ≤ p.A) :
    let a := p.repair certs i j c m S (X i) (X j) f n
    (∀ v, a.val v = debits (X i) (X j) c m f (n*p.t) v) ∧
    a.time ≤ 8+128*n+4096*p.t*load (n*p.t) c (X i) (X j) m := by
  induction n with
  | zero => simp [repair,debits,load,total]
  | succ r ih =>
    obtain ⟨hv,ht⟩ := ih (by omega)
    have hr : r < p.A := by omega
    have hh := (clean_iff hx hm hr (hs r hr) hi hj c).trans (clear_iff hc hr)
    have hl : load ((r+1)*p.t) c (X i) (X j) m =
        load (r*p.t) c (X i) (X j) m + spent (X i) (X j) c m p.t r := by
      unfold load; rw [Nat.succ_mul,Mix.total_plus]; rfl
    have hd (v : Nat) : debits (X i) (X j) c m f ((r+1)*p.t) v =
        debits (X i) (X j) c m f (r*p.t) v +
        total p.t (fun u => expense (X i) (X j) c m f (pair p.t r u) v) := by
      unfold debits; rw [Nat.succ_mul,Mix.total_plus]; rfl
    rw [repair]
    dsimp only
    rw [hl,Nat.mul_add (4096*p.t)]
    split
    · rename_i he
      have hz := hh.mp he
      refine ⟨fun v => ?_,by dsimp only [Work.charge]; omega⟩
      have hh' : total p.t (fun u => expense (X i) (X j) c m f (pair p.t r u) v) ≤
          spent (X i) (X j) c m p.t r := by
        apply count_le; exact fun _ _ h => (Bool.and_eq_true_iff.mp h).1
      dsimp only [Work.charge]; rw [hv,hd]; omega
    · rename_i he
      have hp := Nat.pos_of_ne_zero (fun e => he (hh.mpr e))
      have := Nat.le_mul_of_pos_right (4096*p.t) hp
      exact ⟨fun v => by dsimp only; rw [scatter_spec,hv,hd],by dsimp only; omega⟩

end Sim

end RangeMode.Deep
