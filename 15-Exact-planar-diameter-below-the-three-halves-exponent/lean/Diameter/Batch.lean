module

public import Diameter.StoredRows
public import Diameter.Reward

@[expose] public section

/-!
# Running one cell's tests on consecutive slices

The row ranks run from zero to count-1. Every passing row must meet
the trial bound. A question has already absorbed the absolute first
weight and the priority requirement in its bound. No question means
that only the trial bound is imposed.
-/

namespace Diameter.Envelope

structure Trial where
  count : Nat
  score : Nat → Int
  bonus : Nat → Int
  dist : Nat → Nat → Int
  target : Int
  pad : Int

namespace Trial

def f (a : Trial) (x j : Nat) := a.dist x j - a.score x

def eligible (a : Trial) (x : Nat) : Bool :=
  decide (x < a.count ∧ a.target ≤ a.score x + a.bonus x)

def pass (a : Trial) (p : Patterns) (z : Option Question) (x : Nat) : Bool :=
  a.eligible x && match z with
  | none => true
  | some q =>
    (List.range (q.block.hi+1)).all (fun j =>
      decide (q.block.lo ≤ j → q.bound ≤ a.f x j + p.value q.block q.name j))

theorem pass_none (a : Trial) (p : Patterns) (x : Nat) :
    a.pass p none x = true ↔ x < a.count ∧ a.target ≤ a.score x + a.bonus x := by
  simp [pass,eligible]

theorem pass_some (a : Trial) (p : Patterns) (q : Question) (x : Nat) :
    a.pass p (some q) x = true ↔ x < a.count ∧ a.target ≤ a.score x + a.bonus x ∧
      p.pass a.f q x := by
  simp [pass,eligible,Patterns.pass,Bool.and_eq_true,Nat.lt_succ_iff,and_assoc]
  grind

/-- The initial test makes the scan meaningful on an empty neighbor list. -/
def tests (qs : List Question) := none :: qs.map some

def Good (a : Trial) (p : Patterns) (qs : List Question) (x : Nat) :=
  x < a.count ∧ a.target ≤ a.score x + a.bonus x ∧ ∀ q ∈ qs, p.pass a.f q x

theorem good_iff (a : Trial) (p : Patterns) (qs : List Question) (x : Nat) :
    a.Good p qs x ↔ ∀ y ∈ (tests qs).map (a.pass p), y x = true := by
  simp [Good,tests,pass_none,pass_some]
  grind

variable {a : Trial} {p : Patterns} {qs : List Question} {n : Nat}

def Ordered (a : Trial) (n : Nat) :=
  ∀ x y, x < y → y < a.count → Step a.f n x y

def precedes (q r : Question) := q.block.hi < r.block.lo

theorem first (a : Trial) (p : Patterns) (z : Question) :
    Cross (a.pass p none) (a.pass p (some z)) := by
  intro i j _ no _ yes
  have h := (a.pass_some p z i).mp yes
  exact Bool.noConfusion (no.symm.trans ((a.pass_none p i).mpr ⟨h.1,h.2.1⟩))

theorem ordered_cross (ord : a.Ordered n) {q z : Question}
    (top : z.block.hi < n) (lt : precedes q z) :
    Cross (a.pass p (some q)) (a.pass p (some z)) := by
  intro i j ij no before after
  obtain ⟨jn,aj,pj⟩ := (a.pass_some p q j).mp before
  obtain ⟨ine,ai,si⟩ := (a.pass_some p z i).mp after
  refine (a.pass_some p z j).mpr ⟨jn,aj,?_⟩
  intro k lo hi
  have win := si k lo hi
  have claim : a.f i k ≤ a.f j k := by
    apply Classical.byContradiction
    intro bad
    have qi : p.pass a.f q i := by
      intro m qm mq
      have strict := pj m qm mq
      have rel := ord i j ij jn m k (by unfold precedes at lt; omega) (by omega)
      omega
    have := (a.pass_some p q i).mpr ⟨ine,ai,qi⟩
    exact Bool.noConfusion (no.symm.trans this)
  exact Int.le_trans win (Int.add_le_add_right claim _)

theorem test_order (ord : a.Ordered n) (qs : List Question) (p : Patterns)
    (bound : ∀ z ∈ qs, z.block.hi < n) (seq : qs.Pairwise precedes) :
    ((tests qs).map (a.pass p)).Pairwise Cross := by
  rw [tests,List.map_cons,List.pairwise_cons]
  constructor
  · intro z hz
    simp only [List.map_map,List.mem_map,Function.comp_apply] at hz
    obtain ⟨u,_,rfl⟩ := hz
    exact first _ _ _
  rw [List.map_map,List.pairwise_map]
  exact seq.imp_of_mem (fun _ hb h => ordered_cross ord (bound _ hb) h)

end Trial

/-- A stored index can be used on any consecutive range of matching rows,
including when the minimizing small block differs across the slices. -/
structure Slice where
  low : Nat
  store : Shared.Store
  delta : Int
  keyShift : Int
  want : Nat
  penalty : Nat

namespace Slice

def adjusted (z : Slice) (q : Question) : Question := { q with bound := q.bound+z.delta }

def cut (z : Slice) (t : Int) := (t-z.keyShift).toNat

def alt (z : Slice) (t : Int) := (t+(z.penalty : Int)-z.keyShift).toNat

def query (s : Shared) (t : Int) (z : Slice) (q : Option Question) (k : Nat) :=
  (s.ask z.store (q.map z.adjusted) (z.cut t) (z.alt t) z.want z.low k).add 2

def group (z : Slice) : Grouped.Group Slice := ⟨z.low,z⟩

structure Serves (s : Shared) (book : Book) (dict : Array Dictionary) (p : Patterns)
    (a : Trial) (z : Slice) (top : Nat) (xs : List Row) : Prop where
  prepared : z.store = (s.prepare xs).out
  valid : Shared.Layout s book dict p xs
  limits : z.low ≤ top ∧ top ≤ a.count
  ranks : ∀ j, z.low ≤ j → j < top → ∃ x ∈ xs, x.rank = j
  key : ∀ x ∈ xs, z.low ≤ x.rank → x.rank < top →
    (x.key : Int) + z.keyShift - (if x.label = z.want then 0 else (z.penalty : Int)) = a.score x.rank + a.bonus x.rank + a.pad
  values : ∀ x ∈ xs, z.low ≤ x.rank → x.rank < top → ∀ i, i < s.width →
    s.f x i = a.f x.rank i + z.delta

variable {s : Shared} {book : Book} {p : Patterns} {dict : Array Dictionary}
  {names : Nat} {a : Trial} {z : Slice} {top j k : Nat} {xs : List Row}

theorem equivalent (data : Shared.Tables s book dict p names)
    (ready : Serves s book dict p a z top xs) {q : Option Question} (v : Shared.accepts p q)
    (l : z.low ≤ j) (u : j < top) :
    a.pass p q j = true ↔ s.matchRow p xs (q.map z.adjusted) (z.cut (a.target+a.pad))
      (z.alt (a.target+a.pad)) z.want j := by
  have ext (x : Row) (h : x ∈ xs) (e : x.rank = j) :
      a.pass p q j = true ↔
        (z.alt (a.target+a.pad) ≤ x.key ∨ x.label = z.want ∧ z.cut (a.target+a.pad) ≤ x.key) ∧
          s.passing p (q.map z.adjusted) x := by
    subst j
    have val := ready.key x h l u
    have pos := ready.limits.2
    have test : (z.alt (a.target+a.pad) ≤ x.key ∨ x.label = z.want ∧ z.cut (a.target+a.pad) ≤ x.key) ↔
        a.target ≤ a.score x.rank + a.bonus x.rank := by
      unfold cut alt
      split at val <;> omega
    rw [test]
    cases q with
    | none =>
      rw [Trial.pass_none]
      simp only [Shared.passing,Option.map_none,and_true]
      omega
    | some q =>
      have b := (data.width _ (show p.valid q from v).1).2
      rw [Trial.pass_some]
      simp only [Option.map_some,Shared.passing,adjusted,Patterns.pass]
      constructor
      · rintro ⟨_,t,good⟩
        refine ⟨by omega,?_⟩
        intro i lo hi
        have := ready.values x h l u i (by omega)
        have := good i lo hi
        omega
      · rintro ⟨t,good⟩
        refine ⟨by omega,by omega,?_⟩
        intro i lo hi
        have := ready.values x h l u i (by omega)
        have := good i lo hi
        omega
  constructor
  · intro h
    obtain ⟨x,m,e⟩ := ready.ranks j l u
    exact ⟨x,m,e,(ext x m e).mp h⟩
  · rintro ⟨x,m,e,h⟩
    exact (ext x m e).mpr h

theorem query_spec (data : Shared.Tables s book dict p names)
    (ready : Serves s book dict p a z top xs) {q : Option Question} (v : Shared.accepts p q)
    (l : z.low ≤ k) (u : k ≤ top) :
    Rightmost (a.pass p q) z.low k (query s (a.target+a.pad) z q k).out ∧
      (query s (a.target+a.pad) z q k).work ≤ 2 + s.cost a.count := by
  have ok : Shared.accepts p (q.map z.adjusted) := by cases q <;> exact v
  obtain ⟨ans,c⟩ := Shared.ask_spec data ready.valid ok l (cut:=z.cut (a.target+a.pad)) (alt:=z.alt (a.target+a.pad)) (want:=z.want) (pass:=a.pass p q)
    (fun _ lo hi => equivalent data ready v lo (Nat.lt_of_lt_of_le hi u))
  simp only [query,ready.prepared,Meter.add_out,Meter.add_work]
  have le : k-z.low ≤ a.count := by have := ready.limits.2; omega
  exact ⟨ans,Nat.add_le_add_left (Nat.le_trans c
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (depth_mono le)) _)) _⟩

end Slice
end Diameter.Envelope
