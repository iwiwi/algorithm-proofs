module

public import Diameter.Routes

@[expose] public section

namespace Diameter.Climb
open Planar.QCircuit

abbrev Link (V : Type) := V × V
abbrev Layer (V : Type) := Trie (Option (Jump V))

variable {V D : Type} {A : Layout V D} {t : A.Tree}
  {K : V → Nat} {k b i : Nat} {x y : V} {p : Jump V}
  {xs ys : List (Link V)} {ls : List (Layer V)} {T : Layer V}

structure Keys (K : V → Nat) (k : Nat) : Prop where
  size : ∀ x, K x < 2^k
  one : ∀ x y, K x = K y → x = y

def Assigned (xs : List (Link V)) (x : V) := ∃ y, (x,y) ∈ xs

theorem assigned_append : Assigned (xs++ys) x ↔ Assigned xs x ∨ Assigned ys x := by
  simp [Assigned,exists_or]

def fetch (K : V → Nat) (s : Layer V) (x : V) := s.key (K x)

def follow (K : V → Nat) (s : Layer V) (p : Jump V) : Meter (Jump V) :=
  let x := fetch K s p.dest
  ⟨match x.out with
    | some q => join p q
    | none => p,x.work+1⟩

def resolve (K : V → Nat) : List (Layer V) → V → Meter (Jump V)
  | [], x => ⟨stay x,1⟩
  | s::tail,x => (resolve K tail x).next (follow K s)

/-- A path jumps exactly across the previously fixed parent records. -/
structure Closed (K : V → Nat) (t : A.Tree) (old : List (Link V))
    (ls : List (Layer V)) (b : Nat) : Prop where
  path : ∀ x, Valid t x (resolve K ls x).out
  short : ∀ x, (resolve K ls x).out.path.height ≤ b
  stop : ∀ x, ¬Assigned old (resolve K ls x).out.dest
  empty : ∀ x, ¬Assigned old x → (resolve K ls x).out = stay x

theorem Closed.nil (K : V → Nat) (t : A.Tree) : Closed K t [] [] 0 :=
  ⟨fun x => Valid.stay _ _,fun _ => Nat.le_refl _,by simp [Assigned],fun _ _ => rfl⟩

theorem follow_cost (ok : Keys K k) (s : Layer V) (p : Jump V) :
    (follow K s p).work ≤ k+2 := by
  have := s.key_cost (ok.size p.dest)
  simp only [follow,fetch]
  omega

theorem resolve_cost (ok : Keys K k) (ls : List (Layer V)) (x : V) :
    (resolve K ls x).work ≤ 1+ls.length*(k+3) := by
  induction ls with
  | nil => simp [resolve]
  | cons s ls ih =>
    have := follow_cost ok s (resolve K ls x).out
    rw [resolve,Meter.next_work,List.length_cons,Nat.succ_mul ls.length]
    omega

/-- All records at a layer are materialized in a sparse direct index. -/
def store (K : V → Nat) (f : V → V → Meter (Jump V)) :
    List (Link V) → Meter (Layer V)
  | [] => ⟨.empty,1⟩
  | (a,b)::tail =>
    let s := store K f tail
    let j := f a b
    (s.out.put (K a) (some j.out)).add (s.work+j.work+1)

variable {f : V → V → Meter (Jump V)} {rate : Nat}

theorem store_cost (ok : Keys K k) (serve : ∀ u v, (u,v) ∈ xs → (f u v).work ≤ rate) :
    (store K f xs).work ≤ 1+xs.length*(rate+k+2) := by
  induction xs with
  | nil => simp [store]
  | cons pair tail ih =>
    obtain ⟨u,v⟩ := pair
    have := ih (fun a b h => serve a b (.tail _ h))
    have := serve u v (.head _)
    have := (store K f tail).out.put_cost (some (f u v).out) (ok.size u)
    rw [store,Meter.add_work,List.length_cons,Nat.succ_mul tail.length]
    omega

theorem store_spec (ok : Keys K k) (xs : List (Link V))
    (f : V → V → Meter (Jump V)) (x : V) :
    match (fetch K (store K f xs).out x).out with
    | none => ¬Assigned xs x
    | some p => ∃ y, (x,y) ∈ xs ∧ p = (f x y).out := by
  induction xs with
  | nil =>
    simp only [fetch,store,Trie.key_empty]
    change ¬Assigned [] x
    simp [Assigned]
  | cons pair tail ih =>
    obtain ⟨u,v⟩ := pair
    rw [store,Meter.add_out,fetch,Trie.key_put]
    by_cases e : K x = K u
    · rw [ite_eq_left e,ok.one _ _ e]
      exact ⟨v,.head _,rfl⟩
    rw [ite_eq_right e]
    unfold fetch at ih
    cases r : ((store K f tail).out.key (K x)).out with
    | none =>
      rw [r] at ih
      rintro ⟨y,m⟩
      rcases List.mem_cons.mp m with same|hit
      · exact e (congrArg K (congrArg Prod.fst same))
      exact ih ⟨y,hit⟩
    | some q =>
      rw [r] at ih
      obtain ⟨y,m,h⟩ := ih
      exact ⟨_,.tail _ m,h⟩

end Diameter.Climb
