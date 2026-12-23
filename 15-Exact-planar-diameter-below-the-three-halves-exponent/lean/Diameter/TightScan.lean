module

public import Diameter.LocalDistances

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit Climb

variable {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
  {P : Paths A w order} {I : Instance V D} {K : V → Nat}
  {s x : V} {k : Nat} {price : Prices V} {e : Arc V D}
  {es : List (Arc V D)}

abbrev Selected (V D : Type) := Trie (Option (Arc V D))

def test (price : Prices V) (e : Arc V D) : Meter Bool :=
  let a := price e.tail
  let b := price e.head
  ⟨match a.out,b.out with
    | some u,some v => decide (u+e.cost = v)
    | _,_ => false,a.work+b.work+2⟩

def beats (order : D → Nat) (e : Arc V D) : Option (Arc V D) → Bool
  | none => true
  | some g => order e.last < order g.last

def select (K : V → Nat) (order : D → Nat) (price : Prices V) :
    List (Arc V D) → Meter (Selected V D)
  | [] => ⟨.empty,1⟩
  | e::es =>
    let s := select K order price es
    let t := test price e
    let old := s.out.key (K e.head)
    let fee := s.work+t.work+old.work+3
    if t.out && beats order e old.out then (s.out.put (K e.head) (some e)).add fee
    else ⟨s.out,fee⟩

def OptionOf (price : Prices V) (es : List (Arc V D)) (x : V) (e : Arc V D) :=
  e ∈ es ∧ e.head = x ∧ (test price e).out

def Best (price : Prices V) (order : D → Nat) (es : List (Arc V D))
    (x : V) (q : Option (Arc V D)) :=
  (∀ a, q = some a → OptionOf price es x a) ∧
  (∀ e, OptionOf price es x e → ∃ g, q = some g ∧ order g.last ≤ order e.last)

theorem select_cost (key : Keys K k) (ok : Accurate P I s k price) (es : List (Arc V D)) :
    (select K order price es).work ≤ 1+es.length*(6*k+15) := by
  induction es with
  | nil => simp [select]
  | cons e es ih =>
    have := ok.time e.head
    have := ok.time e.tail
    have := (select K order price es).out.key_cost (key.size e.head)
    have := (select K order price es).out.put_cost (some e) (key.size e.head)
    rw [select,List.length_cons,Nat.succ_mul es.length]
    dsimp only
    split <;> simp only [test,Meter.add_work] <;> omega

theorem select_best (key : Keys K k) (order : D → Nat) (price : Prices V)
    (es : List (Arc V D)) (x : V) :
    Best price order es x ((select K order price es).out.key (K x)).out := by
  induction es with
  | nil =>
    rw [select,Trie.key_empty]
    change Best price order [] x none
    simp [Best,OptionOf]
  | cons e es ih =>
    have more {u} (m : OptionOf price es x u) : OptionOf price (e::es) x u :=
      ⟨.tail _ m.1,m.2⟩
    have previous (no : ¬OptionOf price (e::es) x e ∨
        ∃ g, ((select K order price es).out.key (K x)).out = some g ∧
          order g.last ≤ order e.last) :
        Best price order (e::es) x ((select K order price es).out.key (K x)).out := by
      refine ⟨fun a t => more (ih.1 a t),?_⟩
      intro a h
      rcases List.mem_cons.mp h.1 with eq|m
      · subst a; exact no.resolve_left (fun q => q h)
      exact ih.2 _ ⟨m,h.2⟩
    rw [select]
    dsimp only
    split
    next yes =>
      obtain ⟨t,b⟩ := Bool.and_eq_true_iff.mp yes
      rw [Meter.add_out,Trie.key_put]
      split
      next same =>
        have eq := key.one _ _ same
        refine ⟨fun a h => Option.some.inj h ▸
          (show OptionOf price (e::es) x e from ⟨.head _,eq.symm,t⟩),?_⟩
        intro a h
        refine ⟨e,rfl,?_⟩
        rcases List.mem_cons.mp h.1 with ne|m
        · subst a; omega
        obtain ⟨g,hg,le⟩ := ih.2 _ ⟨m,h.2⟩
        rw [←same,hg,beats,decide_eq_true_eq] at b
        omega
      next ne =>
        exact previous (.inl (fun o => ne (congrArg K o.2.1.symm)))
    next no =>
      apply previous
      by_cases good : OptionOf price (e::es) x e
      · right
        rw [good.2.1,good.2.2,Bool.true_and] at no
        cases eq : ((select K order price es).out.key (K x)).out with
        | none => simp [eq,beats] at no
        | some g =>
          rw [eq,beats,decide_eq_true_eq] at no
          exact ⟨g,rfl,by omega⟩
      exact .inl good

end Diameter.Multiple
