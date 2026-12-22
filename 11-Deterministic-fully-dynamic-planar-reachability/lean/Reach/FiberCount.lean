module
public import Reach.GroupedShapes

@[expose] public section

/-! Elementary charging by a bounded number of witnesses per label. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem merge_bound [Listed E] (A B : PredV E) : size (A ⋓ B) ≤ size A + size B := by
  have t := inclusion A B; omega

theorem count_zero [Listed E] (s : ¬ filled A) : size A = 0 := by
  exact Nat.eq_zero_of_not_pos fun p => s (nonzero p)

theorem size_solo [Listed E] (s : ∀ e f, A e → A f → e = f) : size A ≤ 1 := by
  by_cases m : filled A
  · obtain ⟨e,h⟩ := m
    have z : A ⊑ atom e := fun _ t => s _ _ t h
    have v := z.size; rwa [atom_size] at v
  rw [count_zero m]; decide

theorem count2 [Listed E] {e f : E} (t : ∀ i, A i → i=e ∨ i=f) : size A ≤ 2 :=
  Nat.le_trans (size_mono t) (two_size_le e f)

theorem many_fibers [Listed E] (R : V → PredV E) (l : List V)
    (h : ∀ x, x ∈ l → size (R x) ≤ k) : size (fun e => ∃ x, x ∈ l ∧ R x e) ≤ l.length * k := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,List.length_nil,Nat.zero_mul,size_empty]
    exact Nat.le_refl _
  | cons x l ih =>
    have p := h x (List.mem_cons_self)
    have v := ih (fun _ m => h _ (.tail _ m))
    have j := merge_bound (R x) (fun e => ∃ y, y ∈ l ∧ R y e)
    have e : (fun e => ∃ y, y ∈ x::l ∧ R y e) = R x ⋓ (fun e => ∃ y, y ∈ l ∧ R y e) := by
      funext i; simp [List.mem_cons,union,or_and_right,exists_or]
    rw [e,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem charge_fibers [Listed E] [Listed V] {T : PredV V} (R : V → PredV E)
    (f : ∀ e, A e → ∃ x, T x ∧ R x e)
    (h : ∀ x, T x → size (fun e => A e ∧ R x e) ≤ k) : size A ≤ size T * k := by
  obtain ⟨l,u⟩ := listing T
  let r := fun x e => A e ∧ R x e
  have g := many_fibers (k:=k) r l (fun x m => h x ((u.2 x).mp m))
  rw [u.size_eq]
  refine Nat.le_trans (size_mono ?_) g
  intro e t
  obtain ⟨x,m,s⟩ := f _ t
  exact ⟨x,(u.2 x).mpr m,t,s⟩

theorem charge_once [Listed E] [Listed V] {T : PredV V} (R : V → PredV E)
    (f : ∀ e, A e → ∃ x, T x ∧ R x e)
    (h : ∀ x, T x → ∀ e f, A e → A f → R x e → R x f → e=f) : size A ≤ size T := by
  simpa only [Nat.mul_one] using charge_fibers (k:=1) (A:=A) R f
    (fun _ m => size_solo fun _ _ a b => h _ m _ _ a.1 b.1 a.2 b.2)

end Reach.Sep
