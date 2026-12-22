module
public import Reach.DictionaryWrite

@[expose] public section

/-! Build outgoing lists, preserving parallel entries and charging one dictionary insertion per occurrence. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {T S : I → Tree X} {A : I → Option X} {d : I → Bool} {L : I → List Bool}

def Tree.bucket (t : Tree (List X)) (k : Nat) := (t.get k).getD []

def Tree.addTo (t : Tree (List X)) (z : Nat × X) :=
  t.set z.1 (some (z.2 :: t.bucket z.1))

def group (E : List (Nat × X)) := E.foldl Tree.addTo .tip

variable {R : I → Tree (List X)} {E : I → List (Nat × X)}

theorem Quick.bucket (t : Quick Γ R) (k : Quick Γ a) :
    Quick Γ (fun i => (R i).bucket (a i)) := t.lookup k (empty _)

theorem Quick.addTo {p : I → Nat × X} (t : Quick Γ R) (z : Quick Γ p) :
    Quick Γ (fun i => (R i).addTo (p i)) :=
  t.set z.first (z.second.cons (t.bucket z.first)).some

theorem Tree.valid_get {t : Tree X} {B : Nat} (h : valid B (put t)) (k : Nat) :
    valid B (put (t.get k)) := valid_val (valid_sub h _)

theorem Tree.valid_bucket {t : Tree (List X)} {B : Nat} (l : 1 < B)
    (h : valid B (put t)) (k : Nat) : valid B (put (t.bucket k)) := by
  have v := valid_get h k
  unfold bucket
  cases e : t.get k with
  | none => exact (valid_list l).mpr (by simp)
  | some x => exact (valid_opt l).mp v x e

theorem Tree.copies_addTo : Copies (Tree.addTo (X:=X)) := by
  intro B l t z h k
  exact valid_set (v:=some (z.2 :: t.bucket z.1)) l h ⟨l,l,k.2,valid_bucket l h _⟩ _

theorem Quick.group (e : Quick Γ E) :
    Makes Γ (fun i => Alg.group (E i)) (fun i => (E i).length) :=
  e.foldCopy (leaf _) Tree.copies_addTo (fun _ _ _ q u => q.addTo u)

omit [Store X] in
theorem bucket_tip (x : Nat) : (Tree.tip : Tree (List X)).bucket x = [] := by
  rw [Tree.bucket,Tree.tip_get]; rfl

omit [Store X] in
theorem Tree.bucket_add (t : Tree (List X)) (z : Nat × X) (x : Nat) :
    (t.addTo z).bucket x = if z.1 = x then z.2 :: t.bucket x else t.bucket x := by
  rw [addTo,bucket,get_set]
  by_cases h : z.1 = x
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]; rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

def outgoing (E : List (Nat × X)) (k : Nat) :=
  (E.filter (fun z => decide (z.1 = k))).map Prod.snd

omit [Store X] in
theorem bucket_fold (E : List (Nat × X)) (t : Tree (List X)) (k : Nat) :
    (E.foldl Tree.addTo t).bucket k = (outgoing E k).reverse ++ t.bucket k := by
  induction E generalizing t with
  | nil => rfl
  | cons z E ih =>
    rw [List.foldl_cons,ih,Tree.bucket_add]
    by_cases e : z.1=k <;> simp [outgoing,e]

omit [Store X] in
theorem bucket_group (E : List (Nat × X)) (k : Nat) :
    (group E).bucket k = (outgoing E k).reverse := by
  rw [group,bucket_fold,bucket_tip,List.append_nil]

omit [Store X] in
theorem bucket_mem {E : List (Nat × X)} {x : Nat} {y : X} :
    y ∈ (group E).bucket x ↔ (x,y) ∈ E := by
  rw [bucket_group,List.mem_reverse]
  simp [outgoing]

end Reach.Alg
