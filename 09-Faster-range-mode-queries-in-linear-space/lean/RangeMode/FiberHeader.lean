module

public import RangeMode.FiberPivots

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

structure Short (q k : Nat) (v : Bag) : Prop where
  len : v.length < k
  bound : ∀ i ∈ v, i < q

def ticket (q k : Nat) (v : Bag) : Nat := pair (q^k) v.length (mask q v)

def size (q k : Nat) := k*q^k

theorem ticket_low {q k : Nat} {v : Bag} (h : Short q k v) (hq : 0 < q) :
    mask q v < q^k :=
  Nat.lt_of_lt_of_le (mask_lt h.bound) (Nat.pow_le_pow_right hq (Nat.le_of_lt h.len))

theorem ticket_lt {q k : Nat} {v : Bag} (h : Short q k v) (hq : 0 < q) :
    ticket q k v < size q k := pair_lt h.len (ticket_low h hq)

theorem pair_eq {m a b c d : Nat} (hb : b < m) (hd : d < m)
    (he : pair m a b = pair m c d) : a=c ∧ b=d := by
  constructor
  · rw [← pair_fst hb a,he,pair_fst hd]
  rw [← pair_snd hb a,he,pair_snd hd]

theorem ticket_eq {q k : Nat} {v v' : Bag} (h : Short q k v)
    (h' : Short q k v') (hq : 0 < q) (he : ticket q k v = ticket q k v') : v=v' := by
  obtain ⟨hl,hh⟩ := pair_eq (ticket_low h hq) (ticket_low h' hq) he
  exact mask_eq h.bound h'.bound hl hh

def header (q k : Nat) (es vs : Bag) :=
  pair (size q k) (ticket q k es) (ticket q k vs)

theorem header_lt {q k : Nat} {es vs : Bag} (h : Short q k es) (hv : Short q k vs)
    (hq : 0 < q) : header q k es vs < (size q k)^2 := by
  rw [Nat.pow_two]
  exact pair_lt (ticket_lt h hq) (ticket_lt hv hq)

theorem header_eq {q k : Nat} {es vs es' vs' : Bag}
    (h : Short q k es) (hv : Short q k vs)
    (h' : Short q k es') (hv' : Short q k vs')
    (hq : 0 < q) (he : header q k es vs = header q k es' vs') :
    es=es' ∧ vs=vs' := by
  obtain ⟨he,hf⟩ := pair_eq (ticket_lt hv hq) (ticket_lt hv' hq) he
  exact ⟨ticket_eq h h' hq he,ticket_eq hv hv' hq hf⟩

end RangeMode.Fiber
