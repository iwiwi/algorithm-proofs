module

public import Interval.BulkPass
public import Interval.HighCuts

@[expose] public section

/-! Source capacities and the instructions used at collection. -/
namespace Interval.Retention

abbrev Mask := Nat → Option Out

def Separated (f : Mask) (xs : List Nat) : Prop :=
  xs.Pairwise (fun x y => ∃ z, x ≤ z ∧ z ≤ y ∧ f z ≠ f x)

def alternates (f : Mask) : List Nat → Prop
  | [] => True
  | x::xs =>
    (f x = none → ∀ y, xs.head? = some y → f y ≠ none) ∧ alternates f xs

def entries (f : Mask) (xs : List Nat) := xs.filter (fun x => (f x).isSome)
def creditBlank (f : Mask) (xs : List Nat) :=
  if xs.head?.bind f = none then 1 else 0

variable {xs A : List Nat} {m : Mask} {B a k r w : Nat} {p : Pool} {f : Fresh}

theorem run_count (alt : alternates m xs) :
    xs.length ≤ 2*(entries m xs).length + creditBlank m xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨step,tail⟩ := alt
    specialize ih tail
    unfold entries at *
    have e : creditBlank m xs ≤ 1 := by unfold creditBlank; split <;> omega
    cases hx : m x with
    | none =>
      simp only [List.length_cons, List.filter_cons,hx,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      rw [show creditBlank m (x::xs) = 1 by simp [creditBlank,hx]]
      cases xs with
      | nil => simp
      | cons y ys =>
        have hit := step hx y rfl
        have : creditBlank m (y::ys) = 0 := by simp [creditBlank,hit]
        omega
    | some z =>
      simp only [List.length_cons,List.filter_cons,hx,Option.isSome_some,ite_true]
      omega

theorem sparse_runs (reg : Regular (scan p) B) (ok : ValidMask B p f A m)
    (within : ∀ i ∈ xs, i ≤ B)
    (alt : alternates (saturate B p m) xs)
    (sep : Separated (saturate B p m) xs) :
    xs.length ≤ 4*min A.length (terminals p B).length + 1 := by
  let g := saturate B p m
  have span : ∀ i ∈ entries g xs, i ≤ B :=
    fun i h => within _ (List.mem_filter.mp h).1
  have hits : ∀ i ∈ entries g xs, g i ≠ none := by
    intro i h no
    have u := (List.mem_filter.mp h).2
    change (g i).isSome = true at u
    rw [no] at u
    contradiction
  have z := marked_runs reg ok span hits (List.Pairwise.filter _ sep)
  have q := run_count alt
  have u : creditBlank (saturate B p m) xs ≤ 1 := by unfold creditBlank; split <;> omega
  unfold g at z
  omega

theorem full_runs (reg : Regular (scan p) B)
    (within : ∀ i ∈ xs, i ≤ B)
    (sep : Separated (fun x => packed (scan p x)) xs)
    (hit : ∀ i ∈ xs, packed (scan p i) ≠ none) :
    xs.length ≤ 2*outputs B p := by
  have distinct : (xs.map (scan p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sep
    intro i j _ mj z eq
    obtain ⟨k,ik,kj,ne⟩ := z
    exact ne (congrArg packed (fiber_interval reg (Nat.le_trans ik kj) (within j mj) eq ik kj))
  unfold outputs
  split
  · exact distinct_outputs reg within (fun i h => terminal_iff.mpr ⟨i,within i h,rfl⟩) distinct
  next low =>
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have u := reg.count (Nat.zero_le x) (within _ (List.mem_cons_self ..))
        unfold high at low
        exact False.elim (hit x (List.mem_cons_self ..) (by
          simp [packed,show (scan p x).count < 2 by omega]))
    simp [empty]

theorem high_positive (p : Pool) (B : Nat) (yes : high p) : 0 < outputs B p := by
  rw [outputs,ite_eq_left yes]
  have m : (scan p 0).last ∈ terminals p B :=
    terminal_iff.mpr ⟨0,Nat.zero_le _,rfl⟩
  exact List.length_pos_of_mem m

theorem patch_charge (reg : Regular (scan p) B) (A : List Nat)
    (yes : high p) (pos : 0 < a) (h : A.length ≤ a)
    (visits : k ≤ 8 + Score.tally (tallCut (scan p) (imageOf p A)) 0 B) :
    k ≤ 16*min a (outputs B p) := by
  have u := potential_bound reg A
  have z := high_positive p B yes
  rw [outputs,ite_eq_left yes] at z ⊢
  omega

theorem collect_charge (reg : Regular (scan p) B) (ok : ValidMask B p f A m)
    (within : ∀ i ∈ xs, i ≤ B)
    (alt : alternates (saturate B p m) xs)
    (sep : Separated (saturate B p m) xs)
    (yes : high p) (pos : 0 < a) (h : A.length ≤ a) :
    xs.length ≤ 16*min a (outputs B p) := by
  have u := sparse_runs reg ok within alt sep
  have z := high_positive p B yes
  rw [outputs,ite_eq_left yes] at z ⊢
  omega

theorem collect_value (o : Sorted p) (ok : ValidMask B p f A m) {x : Nat} (xl : x ≤ B) :
    (saturate B p m x).or (packed (scan (baseOf f p) x)) = packed (scan p x) :=
  inherit_packed o (saturate_good ok x xl)

end Interval.Retention
