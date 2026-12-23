module

public import Diameter.ScoredRows

@[expose] public section

/-!
# Recover all consecutive groups from a monotone integer key

Each nonempty group pays for one endpoint read and one bisection.
The order of the resulting list is the order of the rightmost scan.
-/

namespace Diameter.Envelope

structure Choice where
  group : Nat
  store : Shared.Store
  delta : Int

namespace Choice

abbrev Select := Nat → Meter Choice

def before (select : Select) (g j : Nat) :=
  let z := select j
  (⟨decide (z.out.group < g),z.work+2⟩ : Meter Bool)

def chunks (scale want penalty : Nat) (select : Select) : Nat → Nat → Meter (List Slice)
  | 0, _ => ⟨[],1⟩
  | _+1, 0 => ⟨[],1⟩
  | g+1, j+1 =>
    let h := select j
    let z := bisect (before select h.out.group) 0 (j+1)
    let q := chunks scale want penalty select g z.out
    ⟨⟨z.out,h.out.store,h.out.delta,(scale : Int)*h.out.delta,want,penalty⟩::q.out,h.work+z.work+q.work+5⟩

variable {s : Shared} {B : Book} {D : Array Dictionary} {p : Patterns}
  {r : SheetRows} {v : Nat → Nat → Int} {g : Nat → Int} {c G k n : Nat}
  {sel : Select}

structure Valid (s : Shared) (B : Book) (D : Array Dictionary) (p : Patterns)
    (r : SheetRows) (v : Nat → Nat → Int) (g : Nat → Int) (sel : Select) (G c : Nat) :
    Prop where
  cost : ∀ j, j < r.count → (sel j).work ≤ c
  bound : ∀ j, j < r.count → (sel j).out.group < G
  mono : ∀ i j, i ≤ j → j < r.count → (sel i).out.group ≤ (sel j).out.group
  ready : ∀ j, j < r.count → ∃ js f,
    SheetRows.Usable s r v js f ∧ (sel j).out.store = (SheetRows.make s r f js).out ∧
    ∀ i, i ≤ j → (sel i).out.group = (sel j).out.group →
      i ∈ js ∧ g i = f i + (sel j).out.delta

def rate (c k : Nat) := c+1+(c+3)*k+5

variable (a : SheetRows.Base s B D p r v) (q : Valid s B D p r v g sel G c)
include q

theorem boundary {j : Nat} (h : j < r.count) (cap : r.count < 2^k) :
    let z := bisect (before sel (sel j).out.group) 0 (j+1)
    z.out ≤ j ∧ (∀ i, i < z.out → (sel i).out.group < (sel j).out.group) ∧
      (∀ i, z.out ≤ i → i ≤ j → (sel i).out.group = (sel j).out.group) ∧
      z.work ≤ 1+(c+3)*k := by
  let test := before sel (sel j).out.group
  let y := lastPass (fun i => (test i).out) (j+1)
  have eq (i) : (test i).out = true ↔ (sel i).out.group < (sel j).out.group :=
    decide_eq_true_iff
  have le : y ≤ j := by
    have u : y ≤ j+1 := lastPass_le ..
    apply Nat.le_of_not_gt
    intro l
    have e : y = j+1 := by omega
    exact Nat.lt_irrefl _ ((eq j).mp (lastPass_pass (p:=fun i => (test i).out) (k:=j+1) e))
  have small (i) (l : i < y) : (sel i).out.group < (sel j).out.group := by
    cases e : y with
    | zero => omega
    | succ b =>
      exact Nat.lt_of_le_of_lt (q.mono i b (by omega) (by omega))
        ((eq b).mp (lastPass_pass (p:=fun i => (test i).out) (k:=j+1) e))
  have yes (i) (u : i ≤ j) : (test i).out = true ↔ i < y :=
    ⟨lastPass_greatest (p:=fun i => (test i).out) (k:=j+1) (by omega),fun l => (eq i).mpr (small i l)⟩
  obtain ⟨e,w⟩ := bisect_spec (p:=test) (fee:=c+2) (a:=0) (s:=j+1) (r:=y)
    (l:=k) (by omega) (by omega) (by omega)
    (fun i _ u => ⟨yes i (by omega),Nat.add_le_add_right (q.cost i (by omega)) _⟩)
  dsimp only
  unfold test at e
  rw [e]
  refine ⟨le,small,?_,w⟩
  intro i top ij
  exact Nat.le_antisymm (q.mono i j ij h) (Nat.le_of_not_gt (fun lt =>
    Nat.not_lt_of_ge top ((yes _ ij).mp ((eq _).mpr lt))))

include a

theorem pieces (cap : r.count < 2^k) (want : Nat) (t : Int) (u : Nat) (l : n ≤ r.count)
    (bound : ∀ i, i < n → (sel i).out.group < u) :
    let z := chunks r.bonus.scale want r.bonus.penalty sel u n
    Slices s B D p (r.trial v g want t) z.out n ∧ z.out.length ≤ u ∧
    z.work ≤ 1+rate c k*u := by
  induction u generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_not_pos fun h => Nat.not_lt_zero _ (bound 0 h)
    subst n;exact ⟨.nil,by simp [chunks],by simp [chunks]⟩
  | succ u ih =>
    cases n with
    | zero => exact ⟨.nil,by simp [chunks],by simp [chunks]⟩
    | succ j =>
      have h : j < r.count := l
      let z := bisect (before sel (sel j).out.group) 0 (j+1)
      obtain ⟨le,sm,eq,w⟩ := boundary q h cap
      obtain ⟨js,f,vf,store,shift⟩ := q.ready j h
      have bj := bound j (Nat.lt_succ_self _)
      obtain ⟨t₀,d,time⟩ := ih (n:=z.out) (Nat.le_trans le (Nat.le_of_lt h)) (by
        intro i hi
        have s := sm i hi
        omega)
      have sg := SheetRows.serves a vf want t (Nat.le_succ_of_le le) l
        (g':=g) (δ:=(sel j).out.delta)
        (fun i b e => shift i (Nat.le_of_lt_succ e) (eq i b (Nat.le_of_lt_succ e)))
      rw [←store] at sg
      rw [chunks]
      refine ⟨.cons sg t₀,Nat.succ_le_succ d,?_⟩
      have := q.cost j h
      rw [Nat.mul_succ]
      dsimp only
      unfold z at *
      unfold rate at *
      omega

theorem spec (cap : r.count < 2^k) (want : Nat) (t : Int) :
    let z := chunks r.bonus.scale want r.bonus.penalty sel G r.count
    Slices s B D p (r.trial v g want t) z.out r.count ∧ z.out.length ≤ G ∧
    z.work ≤ 1+rate c k*G :=
  pieces a q cap _ _ _ (Nat.le_refl _) q.bound

end Choice
end Diameter.Envelope
