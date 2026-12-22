module
public import Reach.Stream

@[expose] public section

/-! Lift exact local runs to a whole archive and a forest of archives.
The last index is the sum of the signed-input and compression meters. -/
namespace Reach.Tape
open Flux
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {M : E → Rel Nat} {B W : Nat} {bank : Cache}
    {f visits vol n : Nat} {h : Archive M B W R}

inductive Evaluation (bank : Cache) : {R : Panel p d r L} →
    Archive M B W R → Nat → Nat → Nat → Nat → Prop where
  | share {R : Panel p d r L} (h : Archive M B W R) (b : Bool) (old : Entries) :
      bank h.layout old → h.records = old.map (reflect b) → Evaluation bank h 0 1 0 0
  | leaf {R : Panel p d r L} (t : Table M B W R) (l : List E) (eq : l = R.edges) (tiny : R.edges.length ≤ 3)
      {k} (made : LeafMade t k) :
      Evaluation bank (.leaf t l eq tiny) 1 1 (itemCost R t + l.length) k
  | bind {R : Panel p d r L} {C : Bool → Panel p d r L} (t : Table M B W R) (join : Union R C) (child : ∀ i, Archive M B W (C i))
      {n visit charge scans : Bool → Nat} {k} (made : ForkMade t join child k) :
      (∀ i, Evaluation bank (child i) (n i) (visit i) (charge i) (scans i)) →
      Evaluation bank (.fork t join child) (n false + n true + 1)
        (visit false + visit true + 1)
        (charge false + charge true + itemCost R t +
         itemCost (C false) (child false).table + itemCost (C true) (child true).table)
        (scans false + scans true + k)

theorem Repair.evaluated (q : Repair bank h f visits vol) :
    ∃ scans, Evaluation bank h f visits vol scans := by
  induction q with
  | share t b old hit eq => exact ⟨_,.share t b old hit eq⟩
  | leaf t l eq tiny made =>
    obtain ⟨k,m⟩ := made
    exact ⟨_,.leaf t l eq tiny m⟩
  | bind t z c made _ ih =>
    obtain ⟨k,m⟩ := made
    exact ⟨_,.bind t z c m (scans := fun i => (ih i).choose) (fun i => (ih i).choose_spec)⟩

theorem Evaluation.cost (q : Evaluation bank h f visits vol n) :
    n ≤ tableRate W * vol := by
  induction q with
  | share => exact Nat.zero_le _
  | leaf t l eq _ made => subst l; exact made.bound
  | @bind R C t z c _ _ charge scans k made _ ih =>
    have p := Nat.add_le_add (Nat.add_le_add (ih false) (ih true)) made.bound
    rw [←Nat.mul_add,←Nat.mul_add,forkSize] at p
    simpa only [Nat.add_assoc] using p

end Reach.Tape

namespace Reach.Pairs
open Thirds Tape Flux Ports Model Cost
variable {V E : Type} [DecidableEq V] {N : V → Nat} {B : V → VertexTree V}
  {n pay work time scans i : Nat} {G : List (Group n V E)} {o a u : Cache}

def EvaluatedLine (c : Component n) (v : c.Tree) (g : c.Alloc) (l : c.Saved v g)
    (bank : Cache) (work total scans : Nat) :=
  (∃ f seen vol, Evaluation bank l.info f seen vol scans ∧
    work = traffic f seen vol ∧ total = seen+vol) ∨
  (work = 0 ∧ total = 0 ∧ scans = 0 ∧ bank l.info.layout l.info.records)

inductive Executed (N : V → Nat) (B : V → VertexTree V) (bank : Cache) :
    List (Group n V E) → Cache → Cache → Nat → Nat → Nat → Nat → Prop where
  | empty : Executed N B bank [] EmptyCache EmptyCache 0 0 0 0
  | add {g : Group n V E} {G : List (Group n V E)} {v : g.c.Tree} {a : g.c.Alloc}
      (l : g.c.Saved v a) {o u : Cache} {pay time work x y s k : Nat} :
      loaded N B g v a l → EvaluatedLine g.c v a l bank x y s →
      Executed N B bank G o u pay work time k →
      Executed N B bank (g::G) (combined (g.c.trace v) o) (combined l.info.bank u)
        (l.info.payload+l.info.nodes+pay) (x+work) (y+time) (s+k)

theorem Collection.executed (q : Collection N B o G a u pay work time) :
    ∃ k, Executed N B o G a u pay work time k := by
  induction q with
  | empty => exact ⟨_,.empty⟩
  | add l ok b _ ih =>
    obtain ⟨_,z⟩ := ih
    rcases b with ⟨f,v,m,h,rfl,rfl⟩|⟨rfl,rfl,t⟩
    · obtain ⟨_,e⟩ := h.evaluated
      exact ⟨_,.add l ok (.inl ⟨_,_,_,e,rfl,rfl⟩) z⟩
    exact ⟨_,.add l ok (.inr ⟨rfl,rfl,rfl,t⟩) z⟩

theorem Executed.cost (q : Executed N B o G a u pay work time scans) :
    scans ≤ tableRate (arena (6*n)) * time := by
  induction q with
  | empty => exact Nat.zero_le _
  | add l ok b _ ih =>
    rw [Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    rcases b with ⟨_,_,_,h,_,rfl⟩|⟨_,_,rfl,_⟩
    · exact Nat.le_trans h.cost (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    exact Nat.zero_le _

def multiplier (n : Nat) := 1+tableRate (arena (6*n))

theorem multiplier_le (n : Nat) :
    multiplier n ≤ 21025001*(logScale n)^2 := by
  have a := thin_log (n := 6*n) (W := arena (6*n)) (Nat.le_refl _)
  have b := log_rescale (n:=n) (Nat.le_refl _)
  have c : 1 ≤ logScale n := Nat.succ_pos _
  have z := Nat.pow_le_pow_left (show (arena (6*n)).log2+1 ≤ 29*logScale n by omega) 2
  rw [Nat.mul_pow] at z
  have u : 1 ≤ (logScale n)^2 := Nat.pow_pos c
  unfold multiplier tableRate
  omega

theorem scale_bill {b C d : Nat} (h : bound n 1 b C d time)
    (v : i ≤ multiplier n * time) : bound n 1 b (21025001*C) (d+2) i := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans v
    (Nat.mul_le_mul_right _ (multiplier_le n))) b)
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [←Nat.mul_assoc,←Nat.mul_pow,Nat.pow_add]
  exact Nat.le_of_eq (by congr 2; ac_rfl)

end Reach.Pairs
