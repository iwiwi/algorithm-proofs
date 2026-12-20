module

public import DynamicLIS.MachineSigned

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Flat
open Machine Measured
variable {K T : Type} {xs ys : List T} {a b : T} {x y p q : Value K}
  {i j k n t u W : Nat} {self f g : Code}

/-- A measured sequence consisting of explicit records only. -/
structure Table (K T : Type) where
  enc : T → Value K
  measure : List T → Value K
  zero : measure [] = .nat 0

variable {A : Table K T}

def Table.schema (A : Table K T) : Schema K T where
  atom xs p := ∃ a, xs=[a] ∧ p=A.enc a
  summary := A.measure
  empty := A.zero
  valid _ := True
  pre := fun _ => trivial
  post := fun _ => trivial

abbrev Root (A : Table K T) (xs : List T) (x : Value K) := Stores A.schema xs x

structure Ready (A : Table K T) (W : Nat) (xs : List T) (x : Value K) : Prop where
  root : Root A xs x
  fits : 3*xs.length≤W

def vacant (A : Table K T) := box A.schema 0 [] (.nat 0)
def unit (A : Table K T) (a : T) := box A.schema 1 [a] (A.enc a)

theorem unit_node : Node A.schema 1 [a] (unit A a) :=
  .tip (Nat.zero_lt_succ _) ⟨a,rfl,rfl⟩

theorem vacant_node : Node A.schema 0 [] (vacant A) := .empty

theorem Root.unit_eq (hx : Root A [a] x) : x=unit A a := by
  obtain ⟨n,hn⟩ := hx
  have hp := hn.positive (Nat.zero_lt_succ _)
  have hl := hn.count
  rw [show n=1 by simp only [List.length_cons,List.length_nil] at hl;omega] at hn
  obtain ⟨_,⟨z,he,rfl⟩,rfl⟩ := hn.one
  cases he
  rfl

theorem Root.vacant_eq (hx : Root A [] x) : x=vacant A := by
  obtain ⟨n,hn⟩ := hx
  exact (hn.zero (Nat.eq_zero_of_le_zero hn.count)).2

theorem Ready.nil (A : Table K T) (W : Nat) : Ready A W [] (vacant A) :=
  ⟨⟨_,vacant_node⟩,Nat.zero_le _⟩

def access (mix : Code) :=
  (Code.thenDo (.pair lo (.pair hi (.sum hi .one))) (slice mix .zero)).getR

def accessCost (W t : Nat) := windowCost W t 0 + 27

def wrap (score : Code) := boxCode .one .one score .copy

variable [LT K] [DecidableLT K] {mix score : Code}

structure Engine (A : Table K T) (W : Nat) (mix score : Code) (t : Nat) : Prop where
  mixer : Mixer A.schema W mix t
  single : ∀ {a : T} {caller}, Runs W caller score (A.enc a) (A.measure [a]) t

theorem cutter (A : Table K T) (W : Nat) : Cutter A.schema W .zero 0 := by
  constructor
  rintro _ _ _ _ ⟨a,rfl,_⟩ _ _ hi hj
  rw [List.length_cons,List.length_nil] at hj
  omega

theorem Engine.wrap (h : Engine A W mix score t) (a : T) :
    Runs W self (Flat.wrap score) (A.enc a) (unit A a) (t+12) := by
  have hp := h.mixer.big
  have hw := Runs.one (K:=K) (by omega : 0<W) (self:=self) (x:=A.enc a)
  exact ((hw.pair (hw.pair h.single)).pair Runs.copy).weaken (by omega)

theorem Engine.access (h : Engine A W mix score t) (hx : Ready A W xs x)
    (hi' : i<xs.length) :
    Runs W self (Flat.access mix) (.pair x (.nat i)) (A.enc xs[i]) (accessCost W t) := by
  obtain ⟨z,hz,hn⟩ := h.mixer.slice (self:=self) (cutter A W) hx.root trivial
    hx.fits (i:=i) (j:=i+1) (by omega)
  rw [segment_one hi'] at hn
  rw [Root.unit_eq hn] at hz
  have hw := hx.fits
  have f : Runs W self hi (.pair x (.nat i)) (.nat i) 1 := .right
  have g := Runs.left.pair (f.pair (f.sum (Runs.one (by omega)) (by omega)))
  exact (g.seq hz).getR.weaken (by unfold accessCost;omega)

theorem Ready.size (hx : Ready A W xs x) (h : Runs W self f y x t) :
    Runs W self (len f) y (.nat xs.length) (t+9) := by
  obtain ⟨_,hn⟩ := hx.root
  exact hn.size h

theorem Ready.measure (hx : Ready A W xs x) (h : Runs W self f y x t) :
    Runs W self (Measured.agg f) y (A.measure xs) (t+9) := by
  obtain ⟨_,hn⟩ := hx.root
  exact hn.measure h

theorem Engine.split (h : Engine A W mix score t) (hx : Ready A W xs x) (i : Nat) :
    ∃ l r, Runs W self (splitAt mix .zero) (.pair x (.nat i)) (.pair l r)
      (splitCost W t 0) ∧ Ready A W (xs.take i) l ∧ Ready A W (xs.drop i) r := by
  obtain ⟨l,r,hg,hl,hr⟩ := h.mixer.split (self:=self) (i:=i) (cutter A W) hx.root
    trivial hx.fits
  have := hx.fits
  exact ⟨l,r,hg,⟨hl,by rw [List.length_take];omega⟩,hr,by rw [List.length_drop];omega⟩

theorem Engine.join (h : Engine A W mix score t) (hx : Ready A W xs x)
    (hy : Ready A W ys y) (hw : 3*(xs++ys).length≤W) :
    ∃ z,Runs W self (Measured.join mix) (.pair x y) z (joinCost W t) ∧
      Ready A W (xs++ys) z := by
  obtain ⟨a,z,hg,hn⟩ := h.mixer.concat (self:=self) hx.root hy.root trivial hw
  exact ⟨z,hg,⟨a,hn⟩,hw⟩

end DynamicLIS.Flat
