module
public import Reach.Keyed

@[expose] public section

/-! Partial assignments to a bounded set extend using any unused
slot. A new star can keep every slot at which its ordered adjacency
already existed. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {X : Type} {l : List X} {f : X → Nat} {P : PredV X} {k : Nat}

structure Slots (l : List X) (f : X → Nat) (k : Nat) : Prop where
  small : ∀ x, x ∈ l → f x < k
  inj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y

theorem vacant (l : List Nat) (h : l.length < k) : ∃ v, v < k ∧ v ∉ l := by
  apply Classical.byContradiction
  intro e
  have u : List.range k ⊆ l := by
    intro v m
    exact Classical.byContradiction (fun n => e ⟨v,List.mem_range.mp m,n⟩)
  have := Same.smaller List.nodup_range u
  rw [List.length_range] at this; omega

theorem extend_slots {t : List X} (g : Slots l f k)
    (n : (l++t).length ≤ k) :
    ∃ h, Slots (l++t) h k ∧ ∀ x, x ∈ l → h x = f x := by
  classical
  induction t generalizing f l with
  | nil => exact ⟨f,by simpa,fun _ _ => rfl⟩
  | cons x t ih =>
    rw [← List.singleton_append,← List.append_assoc] at n ⊢
    have one : ∃ u, Slots (l++[x]) u k ∧ ∀ a, a ∈ l → u a = f a := by
      by_cases mem : x ∈ l
      · have sub : l++[x] ⊆ l := by
          intro a t
          exact (List.mem_append.mp t).elim id (fun z => (List.mem_singleton.mp z).symm ▸ mem)
        exact ⟨f,⟨fun _ m => g.small _ (sub m),
          fun _ m _ s => g.inj _ (sub m) _ (sub s)⟩,fun _ _ => rfl⟩
      obtain ⟨v,small,miss⟩ := vacant (l.map f) (k := k)
        (by simp at n ⊢; omega)
      let u := fun a => if a = x then v else f a
      have z (a) (m : a ∈ l) : u a = f a := ite_eq_right (fun (e : a = x) => mem (e ▸ m))
      have q : u x = v := ite_eq_left rfl
      refine ⟨u,⟨?_,?_⟩,z⟩
      · intro a m
        rcases List.mem_append.mp m with t|t
        · rw [z a t]; exact g.small a t
        rw [List.mem_singleton.mp t,q]; exact small
      intro a h b m e
      simp only [List.mem_append,List.mem_singleton] at h m
      rcases h with h|rfl <;> rcases m with m|rfl
      · rw [z a h,z b m] at e; exact g.inj _ h _ m e
      · rw [z a h,q] at e; exact (miss (List.mem_map.mpr ⟨_,h,e⟩)).elim
      · rw [q,z b m] at e; exact (miss (List.mem_map.mpr ⟨_,m,e.symm⟩)).elim
      · rfl
    obtain ⟨u,w,r⟩ := one
    obtain ⟨v,p,b⟩ := ih w n
    exact ⟨v,p,fun a h => (b a (List.mem_append_left _ h)).trans (r _ h)⟩

theorem slots_complete (size : l.length ≤ k) (small : ∀ x, x ∈ l → P x → f x < k)
    (inj : ∀ x, x ∈ l → P x → ∀ y, y ∈ l → P y → f x = f y → x = y) :
    ∃ g, Slots l g k ∧ ∀ a, a ∈ l → P a → g a = f a := by
  classical
  let u := fun x => decide (P x)
  have part := List.filter_append_perm u l
  have left : Slots (l.filter u) f k := by
    have hit (x) (g : x ∈ l.filter u) : x ∈ l ∧ P x :=
      ⟨(List.mem_filter.mp g).1,of_decide_eq_true (List.mem_filter.mp g).2⟩
    exact ⟨fun x m => small _ (hit x m).1 (hit x m).2,fun x m y n =>
      inj x (hit x m).1 (hit x m).2 y (hit y n).1 (hit y n).2⟩
  obtain ⟨g,s,h⟩ := extend_slots left (Nat.le_trans (Nat.le_of_eq part.length_eq) size)
  exact ⟨g,⟨fun _ m => s.small _ (part.symm.subset m),
    fun _ a _ b => s.inj _ (part.symm.subset a) _ (part.symm.subset b)⟩,
    fun x l p => h x (List.mem_filter.mpr ⟨l,decide_eq_true p⟩)⟩

end Reach.Naming
