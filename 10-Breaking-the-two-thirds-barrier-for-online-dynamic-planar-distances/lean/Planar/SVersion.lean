module
public import Planar.SChanging

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece Credit Target
open scoped Classical
variable {D E W : Nat} {a : Problem D E}

namespace Problem
variable (a : Problem D E)
abbrev J := a.branch.C.I
def tile (W : Nat) (j : a.J) : Tile W :=
  ⟨a.branch.sub W j,(a.top W).next j,a.z,a.zpos⟩
abbrev localPrice (w : Weights a.m) := a.branch.price (a.prices w)

theorem child (W : Nat) {w : Weights a.m} (l : a.legal w) (j : a.J) :
    (a.tile W j).legal (a.localPrice w j) :=
  a.branch.legal W (a.bounded l) j

theorem replace {w : Weights a.m} (l : a.legal w) (e : Fin a.m) {v} (b : v ≤ a.W) :
    a.legal (set w e v) := by
  intro i;unfold set;split
  · exact b
  exact l _

end Problem

structure Version (W : Nat) (a : Problem D E) where
  w : Weights a.m
  legal : a.legal w
  child : ∀ j, Epoch (a.tile W j)
  sync : ∀ j, (child j).w = a.localPrice w j
  live : ∀ j, Generated (child j)

namespace Version
variable (u : Version W a)
def directory := sparse a.branch.tag (fun j => (u.child j).save) a.branch.children
def data := pair (a.plan W) u.directory
def credit := total (fun j => (u.child j).credit) a.branch.children

theorem read (j) : Trie.get u.directory (a.branch.tag j) = (u.child j).save :=
  sparse.entry a.branch.inj (a.branch.mem _) _

end Version

def Problem.first (a : Problem D E) (W : Nat) (w : Weights a.m) (l : a.legal w) :
    Version W a :=
  ⟨w,l,fun j => (a.tile W j).fresh _ (a.child W l j),fun _ => rfl,fun _ => .fresh _ _⟩

theorem charge_one {T : Type} (l : List T) (h : l.Nodup) (x : T) (m : x ∈ l)
    (u v : T → Nat) (a b : Nat) (same : ∀ y, y ≠ x → v y = u y)
    (pay : a + v x ≤ b + u x) : a + total v l ≤ b + total u l := by
  have p := List.perm_cons_erase m
  rw [total_perm p,total_perm p,total,total,←Nat.add_assoc,←Nat.add_assoc]
  rw [total_congr (l.erase x) v u (fun y h' => same _ (h.mem_erase_iff.mp h').1)]
  exact Nat.add_le_add_right pay _

structure Assignment (W : Nat) (a : Problem D E) where
  old : Version W a
  e : Fin a.m
  v : Nat
  legal : v ≤ a.W

namespace Assignment
variable (r : Assignment W a)
abbrev dart := a.wire r.e
abbrev owner := a.branch.owner r.dart
abbrev key := a.branch.edge r.dart
def task : Amend (a.tile W r.owner) :=
  ⟨r.old.child r.owner,r.key,r.v,Nat.le_trans r.legal a.large⟩
def w := set r.old.w r.e r.v

def child (j : a.J) : Epoch (a.tile W j) :=
  if h : j = r.owner then h.symm ▸ r.task.next else r.old.child j

theorem hit : r.child r.owner = r.task.next := by rw [child,dite_eq_left rfl]
theorem miss (j : a.J) (h : j ≠ r.owner) : r.child j = r.old.child j := dite_eq_right h

theorem sync (j : a.J) : (r.child j).w = a.localPrice r.w j := by
  unfold Problem.localPrice w
  rw [a.change]
  by_cases h : j = r.owner
  · subst j
    erw [r.hit,r.task.next_w,a.branch.edit W]
    exact congrArg (fun u => (a.tile W r.owner).s.change u r.key r.v) (r.old.sync _)
  · rw [r.miss _ h,r.old.sync]
    exact (a.branch.C.untouched _ _ _ _ _ (Ne.symm h)).symm

theorem live (j : a.J) : Generated (r.child j) := by
  by_cases h : j = r.owner
  · subst j;rw [r.hit];exact Generated.next _ (r.old.live _)
  rw [r.miss j h];exact r.old.live _

def next : Version W a :=
  ⟨r.w,a.replace r.old.legal r.e r.legal,r.child,r.sync,r.live⟩
abbrev work := r.task.work
abbrev bill := r.task.bill

theorem set :
    Trie.set r.old.directory (a.branch.tag r.owner) r.task.next.save = r.next.directory := by
  rw [←r.hit]
  exact sparse.edit (g:=fun j => (r.child j).save) a.branch.inj a.branch.unique
    (a.branch.mem _) (fun j _ h => congrArg Epoch.save (r.miss _ h).symm)

theorem amortized : r.work + r.next.credit ≤ r.bill + r.old.credit := by
  apply charge_one a.branch.children a.branch.unique r.owner (a.branch.mem _) _
    (fun j => (r.child j).credit)
  · intro j h;rw [r.miss j h]
  rw [r.hit];exact r.task.amortized

end Assignment
end Planar.SCPU
