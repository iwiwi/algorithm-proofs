module
public import Reach.PanelFeed

@[expose] public section

/-! The scan charge starts at the tabulated geometry of the new
panel and the two child tables. It includes creation of the signed
list, path computation, positions, and the full compression meter. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat} {t : Ledger R C}
    {m : DoublePins C → DoublePins C} {w : Route t}

def itemCost (R : Panel p d r L) (t : Table M B W R) := t.arcs.length + R.count + 1

def tableRate (W : Nat) := 25000*(W.log2+1)^2

noncomputable def tableCharge (R : Panel p d r L) (B W : Nat) (l : List Arc) (setup : Nat) :=
  setup + Code.meter R.page.view l (R.start B W)

def Written (u : Table M B W R) (l : List Arc) :=
  u.arcs = Code.compress R.page.view l (R.start B W) ∧
  Feed.Produced p R.page.view (R.entry M (R.start B W)) l

def leafSetup (R : Panel p d r L) := 20*(R.count + R.edges.length + 1)

def LeafMade (u : Table M B W R) (bill : Nat) :=
  ∃ a, Feed.Flags p M a ∧ Written u (Feed.bottom R a) ∧
    bill = tableCharge R B W (Feed.bottom R a) (leafSetup R)

def oldLists (child : ∀ i, Archive M B W (C i)) := fun i => (child i).table.arcs

def forkSize (u : Table M B W R) (child : ∀ i, Archive M B W (C i)) :=
  itemCost R u + itemCost (C false) (child false).table + itemCost (C true) (child true).table

def forkSetup [DecidableEq E] [DecidableEq (Window C)]
    (t : Ledger R C) (m : DoublePins C → DoublePins C)
    (tab : Bool → List Arc) (l : List Arc) :=
  let J := Feed.segments R C m
  let walk := if R.page.two then (Feed.path t R.page.f).work else 0
  20*(1 + Feed.size C + R.count + (tab false).length + (tab true).length +
    t.labels.length + walk + (J false).length + (J true).length +
    (J false).flatten.length + (J true).flatten.length + l.length)

inductive ForkMade (u : Table M B W R) (z : Union R C)
    (child : ∀ i, Archive M B W (C i)) : Nat → Prop where
  | run [DecidableEq E] [DecidableEq (Window C)] [DecidableEq (DoublePins C)]
      {m : DoublePins C → DoublePins C} {t : Ledger R C} {w : Route t}
      {a : Signal (Dart E)} (k : Pairing R C m) (h : Filed t m) (v : w.via = linkedAt z)
      (o : Oriented p M) (f : Feed.Flags p M a)
      (out : Written u (Feed.incoming z w m (oldLists child) a)) :
      ForkMade u z child (tableCharge R B W (Feed.incoming z w m (oldLists child) a)
        (forkSetup t m (oldLists child) (Feed.incoming z w m (oldLists child) a)))

theorem normalize {u : Table M B W R} {l : List Arc} {setup vol : Nat}
    (a : Written u l) (b : setup ≤ 1000*vol) (v : l.length+R.count+1 ≤ 2*vol) :
    tableCharge R B W l setup ≤ tableRate W * vol := by
  have cmp := Nat.mul_le_mul_left 12000
    (Nat.pow_le_pow_left (Nat.succ_le_succ (lg_mono u.width)) 2)
  have ub := Nat.le_trans a.2.2 (Nat.mul_le_mul cmp v)
  have ll : 1 ≤ (W.log2+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  have ge := Nat.le_mul_of_pos_left vol ll
  rw [Nat.mul_assoc,Nat.mul_left_comm _ 2] at ub
  change Code.meter R.page.view l (R.start B W) ≤ 12000*(2*((W.log2+1)^2*vol)) at ub
  rw [tableCharge,tableRate,Nat.mul_assoc]
  omega

theorem LeafMade.bound {u : Table M B W R} {bill : Nat} (a : LeafMade u bill) :
    bill ≤ tableRate W * (itemCost R u + R.edges.length) := by
  obtain ⟨al,_,out,rfl⟩ := a
  apply normalize out
  · unfold itemCost leafSetup; omega
  · have h : (R.edges.flatMap (Feed.read p al)).length ≤ 2*R.edges.length :=
      flat_bound _ _ 2 (by intro e _; unfold Feed.read; split <;> split <;> simp)
    simp only [Feed.bottom,Feed.reset,List.length_map,itemCost]
    omega

theorem ForkMade.bound {u : Table M B W R} {z : Union R C} {child : ∀ i, Archive M B W (C i)}
    {bill : Nat} (a : ForkMade u z child bill) : bill ≤ tableRate W * forkSize u child := by
  cases a with
  | @run _ _ _ m t w al k h v o f out =>
    let l := Feed.incoming z w m (oldLists child) al
    have len : l.length ≤ (oldLists child false).length + (oldLists child true).length +
        2*(C false).count := by
      unfold l Feed.incoming
      rw [Feed.build_eq]
      have short (b : Strip R C) : (Feed.read p al b.val).length ≤ 2 :=
        (Feed.source o f).pair b.val
      exact Nat.le_trans (Feed.length_bound (oldLists child) (Feed.links z)
        (fun b => Feed.read p al b.val) short w (Feed.segments R C m) R.page.view R.page.f R.page.two)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Feed.link_count z)) _)
    have lb := Feed.label_bound z t
    have j := Feed.segments_ok k false
    have i := Feed.segments_ok k true
    have walk : (if R.page.two then (Feed.path t R.page.f).work else 0) ≤
        1+4*t.labels.length := by
      split
      · rename_i two
        obtain ⟨_,ready,_⟩ := Feed.splice_walk z k h w v
        exact (Feed.solution (ready.exposed two)).2
      · exact Nat.zero_le _
    have width : (Feed.segments R C m false).length + (Feed.segments R C m true).length =
        R.count := by rw [j.2.1,i.2.1]; rfl
    have left := j.1
    have right := i.1
    apply normalize out
    · dsimp only [forkSetup]
      unfold Feed.size at left right lb ⊢
      unfold forkSize itemCost
      unfold l oldLists at len
      unfold oldLists
      omega
    · unfold l oldLists at len
      unfold forkSize itemCost oldLists
      omega

variable [DecidableEq E]

theorem newLeaf (o : Oriented p M) (small : R.small B) (width : R.perimeter W)
    (flat : exactGradients p R.edges) (full : Full d L) :
    ∃ u : Table M B W R, ∃ bill, LeafMade u bill := by
  obtain ⟨a,fl⟩ := Feed.flags p M
  have good := Feed.bottom_ok o fl flat full (R.below small W)
  exact ⟨⟨small,R.from_cut width,_,good.1⟩,_,a,fl,⟨rfl,good⟩,rfl⟩

theorem newFork (o : Oriented p M) (small : R.small B) (width : R.perimeter W)
    (z : Union R C) (child : ∀ i, Archive M B W (C i)) :
    ∃ u : Table M B W R, ∃ bill, ForkMade u z child bill := by
  classical
  obtain ⟨m,k⟩ := z.joinMate
  obtain ⟨t,h⟩ := assemble z k
  obtain ⟨w,v⟩ := route z h
  obtain ⟨a,fl⟩ := Feed.flags p M
  have space := z.arenas M small (fun i => (child i).table.width)
  have good := Feed.incoming_ok (tab := oldLists child) z k h v o fl space
    (fun i => (child i).table.ok)
  exact ⟨⟨small,R.from_cut width,_,good.1⟩,_,.run k h v o fl ⟨rfl,good⟩⟩

end Reach.Tape
