module
public import Reach.PagePatch
public import Reach.CellModel

@[expose] public section

/-! Realizing page visits by scans of disjoint words at finite addresses. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

variable {P Q : List Slot} {j k : Slot} {i l b : Nat}

def space (n : Nat) := (places n).length * stride n

def spot (n : Nat) (j : Slot) (i : Nat) := stride n * (places n).idxOf j + i

theorem fetch_index {L : List Slot} (m : j ∈ L) : L[L.idxOf j]? = some j := by
  induction L with
  | nil => cases m
  | cons a L ih =>
    by_cases t : a=j
    · subst a; simp [List.idxOf_cons_self]
    have k : (a == j) = false := beq_eq_false_iff_ne.mpr t
    have g := ih ((List.mem_cons.mp m).resolve_left (Ne.symm t))
    simpa [List.idxOf_cons,k] using g

theorem spot_inside (m : j ∈ places n) (h : i < stride n) : spot n j i < space n :=
  stripe (List.idxOf_lt_length_iff.mpr m) h

theorem spot_eq (a : j ∈ places n) (f : k ∈ places n) (h : i < stride n) (p : l < stride n)
    (t : spot n j i = spot n k l) : j = k ∧ i = l := by
  have u := unstripe (i:=(places n).idxOf j) h
  have v := unstripe (i:=(places n).idxOf k) p
  unfold spot at t
  rw [t] at u
  have eq := u.1.symm.trans v.1
  have z := fetch_index a
  rw [eq,fetch_index f] at z
  exact ⟨(Option.some.inj z).symm,u.2.symm.trans v.2⟩

def scan (n : Nat) (P : List Slot) :=
  P.flatMap fun j => (List.range (stride n)).map (spot n j)

theorem scan_mem : i ∈ scan n P ↔ ∃ j ∈ P, ∃ l < stride n, spot n j l = i := by
  simp only [scan,List.mem_flatMap,List.mem_map,List.mem_range]

theorem scan_legal (m : P ⊆ places n) : legalRead (space n) (scan n P) := by
  intro i t
  obtain ⟨j,a,l,h,rfl⟩ := scan_mem.mp t
  exact spot_inside (m a) h

theorem scan_length (n : Nat) (P : List Slot) : (scan n P).length = P.length*stride n := by
  unfold scan
  induction P with
  | nil => simp
  | cons j P ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

structure Codec (n b : Nat) where
  encode : Page n → Nat → Nat
  small : ∀ x, valid x → ∀ i, i < stride n → encode x i < b
  inject : ∀ x y, valid x → valid y → equalFor (stride n) (encode x) (encode y) → x=y

theorem codec_exists (h : n+3 ≤ b) : Nonempty (Codec n b) := by
  obtain ⟨f,s,t⟩ := page_words h
  exact ⟨f,s,t⟩

def reflects (C : Codec n b) (S : State n) (M : Mem) :=
  ∀ j ∈ places n, ∀ i < stride n, M (spot n j i) = C.encode (S.page j) i

end Reach.Snapshot
