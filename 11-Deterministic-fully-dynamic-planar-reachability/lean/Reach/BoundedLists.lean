module
public import Reach.Iteration

@[expose] public section

/-! Polynomial word-size bounds for list scans. A bound on individual fields need not bound the length of a list. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {s : I → Nat} {L U : I → List X}

theorem valid_pair {b : Nat} {x : X} {y : Y} :
    valid b (put (x,y)) ↔ valid b (put x) ∧ valid b (put y) := .rfl

theorem valid_list {b : Nat} (h : 1 < b) {l : List X} :
    valid b (put l) ↔ ∀ x ∈ l, valid b (put x) := by
  induction l with
  | nil => exact iff_of_true ⟨by exact Nat.lt_trans (by decide) h,
      by exact Nat.lt_trans (by decide) h⟩ (by simp)
  | cons x xs ih =>
    change (1 < b ∧ valid b (put x) ∧ valid b (put xs)) ↔ _
    simp only [h,true_and,ih,List.forall_mem_cons]

theorem valid_opt {b : Nat} (h : 1 < b) {x : Option X} :
    valid b (put x) ↔ ∀ a, x = some a → valid b (put a) := by
  cases x with
  | none => exact iff_of_true ⟨by exact Nat.lt_trans (by decide) h,
      by exact Nat.lt_trans (by decide) h⟩ (by simp)
  | some x =>
    change (1 < b ∧ valid b (put x)) ↔ _
    simp [h]

theorem bounded.reindex (h : bounded s f) (π : J → I) :
    bounded (s ∘ π) (fun j => f (π j)) :=
  ⟨h.choose, fun j => h.choose_spec (π j)⟩

theorem bounded.first {h : I → X × Y} (q : bounded s h) :
    bounded s (fun i => (h i).1) :=
  ⟨q.choose, fun i => (q.choose_spec i).1⟩

theorem bounded.second {h : I → X × Y} (q : bounded s h) :
    bounded s (fun i => (h i).2) :=
  ⟨q.choose, fun i => (q.choose_spec i).2⟩

theorem bounded.get (h : bounded s L) : ∃ c, ∀ i, ∀ x ∈ L i, valid (words (s i) c) (put x) := by
  obtain ⟨c,q⟩ := h
  exact ⟨c+1,fun i => (valid_list (Nat.lt_of_lt_of_le (const_words _ 1)
    (words_mono _ (by omega)))).mp ((q i).up (words_mono _ (by omega)))⟩

theorem bounded.list (h : ∃ c, ∀ i, ∀ x ∈ L i, valid (words (s i) c) (put x)) :
    bounded s L := by
  obtain ⟨c,q⟩ := h
  exact ⟨c+1,fun i => (valid_list (Nat.lt_of_lt_of_le (const_words _ 1)
    (words_mono _ (by omega)))).mpr fun x l => (q i x l).up (words_mono _ (by omega))⟩

theorem bounded.mem (h : bounded s L) (k : ∀ i, f i ∈ L i) : bounded s f :=
  ⟨h.get.choose,fun i => h.get.choose_spec i _ (k i)⟩

theorem bounded.subset (h : bounded s L) (k : ∀ i, U i ⊆ L i) : bounded s U :=
  bounded.list ⟨h.get.choose,fun i x hx => h.get.choose_spec i x (k i hx)⟩

theorem bounded.append (h : bounded s L) (k : bounded s U) :
    bounded s (fun i => L i ++ U i) := by
  obtain ⟨c,q⟩ := h.get
  obtain ⟨d,r⟩ := k.get
  apply bounded.list
  refine ⟨max c d,fun i x hx => ?_⟩
  rcases List.mem_append.mp hx with h|h
  · exact (q i x h).up (words_mono _ (Nat.le_max_left ..))
  · exact (r i x h).up (words_mono _ (Nat.le_max_right ..))

theorem bounded.all (h : bounded (fun i : {z : I × X // z.2 ∈ L z.1} => s i.val.1)
    (fun i => i.val.2)) : bounded s L := by
  obtain ⟨c,q⟩ := h
  exact bounded.list ⟨c,fun i x hx => q ⟨(i,x),hx⟩⟩

theorem bounded.constant (s : I → Nat) (c : Nat) : bounded s (fun _ => c) :=
  ⟨c,fun _ => const_words ..⟩

theorem bounded.flag (s : I → Nat) (u : I → Bool) : bounded s u :=
  ⟨1,fun i => by change (if u i then 1 else 0) < _; have := const_words (s i) 1; split <;> omega⟩

theorem bounded.size (s : I → Nat) : bounded s s :=
  ⟨1,fun i => by change s i < _; simp [words,base]⟩

end Reach.Alg
