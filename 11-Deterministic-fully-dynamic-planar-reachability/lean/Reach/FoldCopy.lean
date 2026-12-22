module
public import Reach.DictionaryPath

@[expose] public section

/-! Iteration preserving the bound on every stored word. Applied to the path of a persistent tree update. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

def Copies (F : Y → X → Y) := ∀ ⦃B : Nat⦄, 1 < B → ∀ ⦃y : Y⦄ ⦃x : X⦄,
  valid B (put y) → valid B (put x) → valid B (put (F y x))

theorem Copies.fold {F : Y → X → Y} {B : Nat} (h : Copies F) (l : 1 < B)
    {v : Y} {p : List X} (s : valid B (put v)) (u : valid B (put p)) :
    valid B (put (p.foldl F v)) := by
  induction p generalizing v with
  | nil => exact s
  | cons x p ih => exact ih (h l s u.2.1) u.2.2

theorem bounded.common {s : I → Nat} (h : bounded s f) (k : bounded s g) :
    ∃ c, ∀ i, 1 < words (s i) c ∧ valid (words (s i) c) (put (f i)) ∧
        valid (words (s i) c) (put (g i)) := by
  obtain ⟨c,q⟩ := h.pair k
  exact ⟨c+1,fun i => ⟨Nat.lt_of_lt_of_le (const_words _ 1) (words_mono _ (by omega)),
    (q i).up (words_mono _ (by omega))⟩⟩

theorem Quick.foldCopy {F : Y → X → Y} (v : Quick Γ L) (u : Quick Γ g)
    (cp : Copies F)
    (body : ∀ {J : Type} (Δ : Env J) (y : J → Y) (x : J → X),
      Quick Δ y → Quick Δ x → Quick Δ (fun j => F (y j) (x j))) :
    Makes Γ (fun i => (L i).foldl F (g i)) (fun i => (L i).length) := by
  let val (i : I) (p : List X) := p.foldl F (g i)
  have k : AccSmall Γ.size L val := by
    obtain ⟨c,r⟩ := u.bound.common v.bound
    refine ⟨c,fun j => cp.fold (r j.home).1 (r j.home).2.1 ?_⟩
    exact (valid_list (r j.home).1).mpr fun x hx => (valid_list (r j.home).1).mp
      (r j.home).2.2 _ (j.subs.1 hx)
  apply quick_scan (val:=val) v k u
  intro J Δ π p x l q e r s
  exact (body Δ _ _ r s).congr (by intro j; simp [val])

theorem Tree.valid_head {t : Tree X} {B : Nat} {v : Option X} (l : 1 < B)
    (h : valid B (put t)) (k : valid B (put v)) :
    valid B (put (t.headWith v)) :=
  (valid_node l).mpr ⟨k,valid_bit h false,valid_bit h true⟩

theorem Tree.copies_restore : Copies (Tree.restore (X:=X)) := by
  rintro B l t ⟨b,s⟩ h k
  have a : valid B (put s) := k.2
  cases b
  · exact (valid_node l).mpr ⟨valid_val a,h,valid_bit a true⟩
  · exact (valid_node l).mpr ⟨valid_val a,valid_bit a false,h⟩

theorem Tree.valid_spine {t : Tree X} {B : Nat} (l : 1 < B) (h : valid B (put t)) (p : List Bool) :
    valid B (put (t.spine p)) := by
  apply (valid_list l).mpr
  induction p generalizing t with
  | nil => simp [spine]
  | cons b p ih =>
    intro a m
    rw [spine] at m
    rcases List.mem_append.mp m with w|w
    · exact ih (valid_bit h b) _ w
    have eq := List.mem_singleton.mp w
    rw [eq]
    refine ⟨?_,h⟩
    cases b
    · exact Nat.lt_trans (show 0 < 1 by decide) l
    · exact l

theorem Tree.valid_set {t : Tree X} {v : Option X} {B : Nat} (l : 1 < B)
    (h : valid B (put t)) (k : valid B (put v)) (i : Nat) :
    valid B (put (t.set i v)) := by
  rw [set,←unfold_change]
  exact copies_restore.fold l (valid_head l (valid_sub h _) k) (valid_spine l h _)

end Reach.Alg
