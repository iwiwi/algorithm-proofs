module

public import Interval.CompactBill

@[expose] public section

namespace Interval.Compact
open Retention Fast Score
variable {a b B C x y : Nat} {l r p q : Pool} {f : Fresh} {A D G : List Nat}
  {u v old : Panel} {g : Transition} {m : Mask}

variable {base : Mask} {load : Nat}

structure Outcome (B load : Nat) (p q : Pool) (f : Fresh) (A : List Nat)
    (old : Panel) (base : Mask) (s : Plan) : Prop where
  valid : Closed B q f A (assemble B q base s)
  ordered : s.breaks.Pairwise (· < ·)
  tests : s.visits = 1+2*s.breaks.length
  allocation : Apply load (fun v => outputs B (three p q f v))
    ((sources B old base).cost s.breaks)

/-- A single deletion in the actual event order. The proof derives
the dirty-terminal identity and the new charges from the deletion.
The represented base is the already updated older prefix. -/
theorem repair_delete {pre post : Pool} {i : Job} {L R : List Nat}
    (j : Joinable B C l r f L R u v) (after : pre ++ post = l ++ r)
    (ord : Sorted (pre ++ i :: post)) (start : Starts B (pre ++ i :: post))
    (cur : Sorted (l++r)) (lo : Starts B (l++r))
    (lower : Regular (scan (baseOf f (l++r))) B)
    (src : ∀ x, x ≤ B → base x = packed (scan (baseOf f (l++r)) x))
    (prev : Closed B (pre ++ i :: post) f G old)
    (sub : L ++ R ⊆ A) (keep : G ⊆ A) (add : i.r ∈ A) (room : A.length ≤ G.length+1)
    (cap : A.length ≤ load) (yes : Retention.high (l++r)) :
    let s := doPlan (revise old (scan post i.r).last (fresh l r f u v)) B
    Outcome B load (pre ++ i :: post) (l++r) f A old base s ∧
    s.visits + 2*Phi B (pre ++ i :: post) G ≤ 23 + 2*Phi B (l++r) A := by
  have change := change_of_delete ord start keep add room
  rw [after] at change
  have less : l ++ r ⊆ pre ++ i :: post := by
    rw [← after]
    exact ((List.Sublist.refl pre).append (.cons i (.refl post))).subset
  have now := regular_scan cur lo
  have test := deletion prev.1 change ord less (j.fresh_ok now sub)
  have e := emit test (Nat.zero_le B) (Nat.le_refl B) (n := B+1) (by omega)
  have k := Nat.le_trans e.bill (deletion_bill change.prior (regular_scan j.ls j.ll) now)
  have gain := tall_gain change.prior change.persist (h := scan (l++r)) (y := (scan post i.r).last)
    (fun x le ne => (change.steady x le ne).1)
  have cut : tally (added (scan (pre ++ i :: post)) (scan (l++r))
      (imageOf (pre ++ i :: post) G) (imageOf (l++r) A)) 0 B ≤ Phi B (l++r) A :=
    Score.mono (Nat.zero_le B) (fun _ _ _ h => h.1)
  have pos := List.length_pos_of_mem add
  refine ⟨⟨assembled cur src e,e.sorted,e.visits,
    apply_bill prev change.prior now lower src (by omega) cap yes ?_⟩,?_⟩
  · unfold doPlan
    omega
  · have := e.visits
    unfold doPlan Phi
    omega

def emptyPanel : Panel := ⟨fun _ => none,fun _ => none⟩

theorem empty_closed (B : Nat) (f : Fresh) : Closed B [] f [] emptyPanel := by
  have v : ValidMask B [] f [] (fun _ => none) := by
    intro x _ h
    simp [scan] at h
  refine ⟨⟨fun _ _ => rfl,v⟩,_,v,?_⟩
  intro x _
  simp [emptyPanel,saturate,Retention.Covered]

theorem repair_fresh (j : Joinable B C l r f A D u v) (cur : Sorted (l++r))
    (lo : Starts B (l++r)) (lower : Regular (scan (baseOf f (l++r))) B)
    (src : ∀ x, x ≤ B → base x = packed (scan (baseOf f (l++r)) x))
    (cap : (A++D).length ≤ load) (pos : 0 < load) (yes : Retention.high (l++r)) :
    let s := doPlan (fresh l r f u v) B
    Outcome B load [] (l++r) f (A++D) emptyPanel base s ∧
    s.visits ≤ 5 + 2*Phi B (l++r) (A++D) := by
  have now := regular_scan cur lo
  have e := emit (j.fresh_ok now (List.Subset.refl _)) (Nat.zero_le B)
    (Nat.le_refl B) (n := B+1) (by omega)
  have k := Nat.le_trans e.bill (build_bill (regular_scan j.ls j.ll) now)
  have reg : Regular (scan []) B := regular_scan (by simp [Sorted]) (by simp [Starts])
  have := e.visits
  refine ⟨⟨assembled cur src e,e.sorted,e.visits,
    apply_bill (empty_closed B f) reg now lower src pos cap yes ?_⟩,?_⟩ <;>
    unfold doPlan <;> omega

/-- A decoded sparse archive page, overlaying the packed base,
satisfies the local input invariant, with no low-count marks. -/
theorem from_export {τ : Domain} {X : Direct.Times τ} {t : Direct.Table τ}
    (h : Direct.DataOK X B p f A t) (ord : Sorted p)
    (src : ∀ x, x ≤ B → base x = packed (scan (baseOf f p) x)) :
    let page := read (exportPage X t B)
    Closed B p f A ⟨fun x => (page x).or (base x),page⟩ := by
  have eq (x : Nat) (le : x ≤ B) :
      read (exportPage X t B) x = saturate B p (trimMask X t) x := by
    rw [export_eq h,read_page _ le]
  refine ⟨⟨?_,?_⟩,_,trimmed h,eq⟩
  · intro x le
    dsimp only
    rw [src x le]
    exact overlay h ord le
  · intro x le
    dsimp only
    rw [eq x le]
    exact saturate_good (trimmed h) x le

end Interval.Compact
