module

public import Interval.OuterInit

@[expose] public section

namespace Interval.OrderedKeys

variable {τ : Domain}

structure State (τ : Domain) where
  core : Core τ
  age : Nat

def openOuter (p : Params) (xs : Pool τ.T) : Result (State τ) :=
  let r := openPool p xs
  ⟨⟨r.state,0⟩,r.answer,r.work,r.peak⟩

def editOuter (p : Params) (s : State τ) (e : Edit τ.T) : Result (State τ) :=
  let r := finishStep p s.core e
  if s.age+1 < p.n then
    ⟨⟨r.state,s.age+1⟩,r.answer,r.work,r.peak⟩
  else
    let b := reset p r.state
    ⟨⟨b.state,0⟩,b.answer,r.work + b.work,r.peak + b.peak⟩

structure Outer (p : Params) (xs : Pool τ.T) (s : State τ) (money : Nat) : Prop where
  young : s.age < p.n
  accounts : ∃ count c, count ≤ p.n + s.age ∧ Holds p count xs s.core c ∧
    money = c + 2*income p*s.age

variable {p : Params} {s : State τ} {cash : Nat} {xs : Pool τ.T} {e : Edit τ.T}

theorem Outer.fresh {u : Core τ} (h : Holds p xs.length xs u cash) :
    Outer p xs ⟨u,0⟩ cash := by
  refine ⟨p.pos, xs.length, cash, h.live.2.1, h, ?_⟩
  change cash = cash + 2*income p * 0
  rw [Nat.mul_zero, Nat.add_zero]

theorem outer_start (v : Valid p.n xs) :
    let r := openOuter p xs
    MaximumPacking xs r.answer ∧ r.peak ≤ 3*capacity p ∧
    ∃ c, Outer p xs r.state c ∧ r.work + c ≤ 5*income p*(1+xs.length) := by
  obtain ⟨ok, pk, c, held, bill⟩ := openPool_ok (p := p) v
  have triple (k : Nat) : k ≤ 3*k := by omega
  have five (k : Nat) : k ≤ 5*k := by omega
  exact ⟨ok, Nat.le_trans pk (triple _), c, Outer.fresh held,
    Nat.le_trans bill (Nat.mul_le_mul_right _ (five _))⟩

theorem outer_step (h : Outer p xs s cash) (a : Legal p.n xs e) :
    let r := editOuter p s e
    MaximumPacking (applyEdit xs e) r.answer ∧ r.peak ≤ 3*capacity p ∧
    ∃ c, Outer p (applyEdit xs e) r.state c ∧ r.work + c ≤ cash + 5*income p := by
  obtain ⟨age, count, c, room, before, eq⟩ := h
  obtain ⟨ok, pk, cn, current, pay⟩ := before.edit a (by omega)
  simp only [editOuter]
  split
  next young =>
    try simp only
    exact ⟨ok, by omega, cn + 2*income p*(s.age+1),
      ⟨young, count+1, cn, by simp only; omega, current, rfl⟩, by rw [Nat.mul_succ]; omega⟩
  next rollover =>
    try simp only
    obtain ⟨ans, temp, cr, newer, bill⟩ := reset_ok current
    have size := current.live.2.1
    have cap := Nat.mul_le_mul_left (2*income p)
      (show 1+(applyEdit xs e).length ≤ s.age+1+1 by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at cap
    exact ⟨ans, by omega, cr, Outer.fresh newer, by omega⟩

/-- The original time values are abstract comparison keys. Only the
slot capacity is bounded by 2^p.w. There is no Bounded hypothesis. -/
def LegalStream (n : Nat) (xs : Pool τ.T) : List (Edit τ.T) → Prop
  | [] => True
  | e :: es => Legal n xs e ∧ LegalStream n (applyEdit xs e) es

def ComparisonTarget {S : Type} (m : Machine S τ.T) (K : Nat) : Prop :=
  ∀ (p : Params) (xs : Pool τ.T) (es : List (Edit τ.T)),
    Valid p.n xs → LegalStream p.n xs es →
    answerChecks m p (K * (p.w+1)^2 * (p.n+1)) xs (m.init p xs)
      (K * (p.w+1)^4 * (1+xs.length+es.length)) es

def price (p : Params) (r : Result (State τ)) : Result (State τ) :=
  {r with work := width p*r.work, peak := width p*r.peak}

def scheduler (τ : Domain) : Machine (State τ) τ.T where
  init p xs := price p (openOuter p xs)
  step p s e := price p (editOuter p s e)

theorem width_le (p : Params) : width p ≤ 10*(p.w+1) := by
  unfold width bits
  omega

theorem price_time (p : Params) :
    width p * (5*income p) ≤ 1638400000 * (p.w+1)^4 := by
  have h := Nat.pow_le_pow_left (width_le p) 4
  rw [Nat.mul_pow] at h
  have g := Nat.mul_le_mul_left 163840 h
  rw [← Nat.mul_assoc] at g
  unfold income
  rw [← Nat.mul_assoc 5, Nat.mul_left_comm, Nat.mul_comm (width p) ((width p)^3),
    ← Nat.pow_succ]
  exact g

theorem price_space (p : Params) :
    width p * (3*capacity p) ≤ 1638400000 * (p.w+1)^2 * (p.n+1) := by
  have h := Nat.pow_le_pow_left (width_le p) 2
  rw [Nat.mul_pow] at h
  have g := Nat.mul_le_mul_left 12288 h
  rw [← Nat.mul_assoc] at g
  have z : 12288*(width p)^2 ≤ 1638400000*(p.w+1)^2 :=
    Nat.le_trans g (Nat.mul_le_mul_right _ (by decide))
  unfold capacity Fast.scale
  rw [← Nat.mul_assoc 3, Nat.mul_left_comm, ← Nat.mul_assoc (width p)]
  rw [Nat.pow_two] at z
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ z

theorem scheduler_target (τ : Domain) : ComparisonTarget (scheduler τ) 1638400000 := by
  intro p s es valid trace
  let time := 1638400000 * (p.w+1)^4
  let space := 1638400000 * (p.w+1)^2 * (p.n+1)
  have go (s : Pool τ.T) (r : Result (State τ)) (c budget : Nat) (es : List (Edit τ.T))
      (hi : Outer p s r.state c) (ok : MaximumPacking s r.answer) (mem : r.peak ≤ space)
      (hs : LegalStream p.n s es)
      (pay : r.work + width p*c + time*es.length ≤ budget) :
      answerChecks (scheduler τ) p space s r budget es := by
    induction es generalizing s r c budget with
    | nil => exact ⟨ok, mem, by omega⟩
    | cons e es ih =>
      obtain ⟨allowed, more⟩ := hs
      obtain ⟨ok', mem', next, hi', cost⟩ := outer_step hi allowed
      have priced := Nat.mul_le_mul_left (width p) cost
      rw [Nat.mul_add, Nat.mul_add] at priced
      have cap := Nat.le_trans (Nat.mul_le_mul_left (width p) mem') (price_space p)
      have timeCap : width p * (5*income p) ≤ time := price_time p
      simp only [List.length_cons, Nat.mul_succ] at pay
      refine ⟨ok, mem, by omega, ih _ ((scheduler τ).step p r.state e) next _ hi' ok' cap more ?_⟩
      change width p * (editOuter p r.state e).work + width p * next +
        time * es.length ≤ budget - r.work
      omega
  obtain ⟨ok, mem, c, hi, pay⟩ := outer_start (p := p) valid
  have cap := Nat.le_trans (Nat.mul_le_mul_left (width p) mem) (price_space p)
  apply go s ((scheduler τ).init p s) c _ es hi ok cap trace
  have init := Nat.mul_le_mul_left (width p) pay
  rw [Nat.mul_add, ← Nat.mul_assoc] at init
  rw [Nat.mul_add _ (1+s.length)]
  exact Nat.add_le_add_right (Nat.le_trans init (Nat.mul_le_mul_right _ (price_time p))) _

end Interval.OrderedKeys
