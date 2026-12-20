module

public import Interval.CompactRows

@[expose] public section

namespace Interval.Compact
open Direct Retention
open OrderedKeys (Tree)
variable {τ : Domain}

structure Sheet (τ : Domain) where
  rank : Nat
  items : Pool τ.T
  cells : Rows

abbrev File (τ : Domain) := List (Sheet τ)

def save (X : Times τ) (t : Tree τ) : Direct.Frames τ → File τ
  | [] => []
  | b::bs => ⟨b.rank,b.items,rows X none t b.patch⟩ :: save X t bs

def jobs : File τ → Pool τ.T
  | [] => []
  | e::s => e.items ++ jobs s

def cells : File τ → Nat
  | [] => 0
  | e::s => e.cells.length + cells s

def highRead (k x : Nat) : File τ → Option Out
  | [] => none
  | e::s => (read (takeAt k e.cells) x).or (highRead k x s)

def lookup (X : Times τ) (s : File τ) (k x : Nat) (test : Job τ.T → Bool) :=
  (highRead k x s).getD (firstJob (image X ((arrange (jobs s)).filter test)) x)

def answer (X : Times τ) (s : File τ) := (lookup X s 0 0 (fun _ => true)).count

variable {X : Times τ} {t : Tree τ} {s : Direct.Frames τ} {p : Pool τ.T}
  {cost age k b a : Nat} {test : Job τ.T → Bool}

theorem save_items (X : Times τ) (t : Tree τ) (s : Direct.Frames τ) :
    jobs (save X t s) = Direct.members s ∧ (save X t s).length = s.length ∧
    cells (save X t s) ≤ price X t s := by
  induction s with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons h s ih =>
    simp only [save,jobs,cells,Direct.members,List.length_cons,price,ih.1,ih.2.1]
    exact ⟨trivial,trivial,Nat.add_le_add (rows_price ..) ih.2.2⟩

theorem packed_lookup (chain : Direct.Chain X t age s p cost)
    (path : Route X none t k b test) (le : a ≤ b) :
    highRead k a (save X t s) = packed (scan (image X (p.filter test)) a) := by
  induction s generalizing age p cost with
  | nil => rw [chain.2.1]; rfl
  | cons h s ih =>
    obtain ⟨reg,f,A,cl,cb,prev,lay,_⟩ := chain
    rw [save,highRead,ih prev]
    exact routed reg lay path le

theorem exact_lookup (chain : Direct.Chain X t age s p cost) (uniq : Distinct p)
    (path : Route X none t k b test) (le : a ≤ b) :
    lookup X (save X t s) k a test = scan (image X (p.filter test)) a := by
  have pm := chain.perm
  have eq := (arrange_order (uniq.perm pm.symm)).unique chain.zone.order
    ((arrange_perm _).trans pm)
  rw [lookup,packed_lookup chain path le,(save_items ..).1,eq]
  exact read_packed _ _

theorem head_eq (chain : Direct.Chain X t age s p cost) (uniq : Distinct p) :
    answer X (save X t s) = Direct.report s := by
  have v := chain.index.root.look (x := .bot) True.intro (Nat.le_refl _)
  have r := exact_lookup chain uniq (Route.top t) (Nat.le_refl _)
  have all : p.filter (fun _ => true) = p := List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [all] at r
  rw [answer]
  change lookup X (save X t s) 0 0 (fun _ => true) = scan (image X p) 0 at r
  rw [r]
  exact v.count.symm

/-- File order is newest first. Dropping any number of sheets
exposes the corresponding prefix of the update history. -/
theorem every_sheet (chain : Direct.Chain X t age s p cost) (uniq : Distinct p)
    (j : Nat) (path : Route X none t k b test) (le : a ≤ b) :
    let stored := (save X t s).drop j
    lookup X stored k a test =
      scan (image X ((arrange (jobs stored)).filter test)) a := by
  induction s generalizing age p cost j with
  | nil => simp [save,lookup,highRead,jobs,arrange,image,scan,firstJob]
  | cons h s ih =>
    cases j with
    | zero =>
      have pm := chain.perm
      have eq := (arrange_order (uniq.perm pm.symm)).unique chain.zone.order
        ((arrange_perm _).trans pm)
      simp only [List.drop_zero,exact_lookup chain uniq path le,(save_items ..).1,eq]
    | succ j =>
      obtain ⟨_,f,_,_,_,prev,_⟩ := chain
      rw [save,List.drop_succ_cons]
      exact ih prev (uniq.sub (q := older X f p) List.filter_sublist) j

end Interval.Compact
