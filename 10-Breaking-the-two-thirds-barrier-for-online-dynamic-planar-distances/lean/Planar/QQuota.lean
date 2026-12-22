module
public import Planar.QMark
public import Planar.QVariation

@[expose] public section

namespace Planar.QCircuit.Index
open Planar.Credit
open scoped Classical
variable {U N : Type} {n H : Nat} (I : Index U n)

theorem count_le {P Q : U → Prop} (p : ∀ x, P x → Q x) : I.count P ≤ I.count Q :=
  I.mono _ p

theorem count_eq {P Q : U → Prop} (p : ∀ x, P x ↔ Q x) : I.count P = I.count Q :=
  congrArg I.count (funext fun x => propext (p x))

theorem count_list {xs : List U} (u : xs.Nodup) {P : U → Prop}
    (p : ∀ x, x ∈ xs ↔ P x) : I.count P = xs.length := by
  rw [←I.len]
  exact (perm_of_unique (I.distinct _) u (fun x => (I.mem _ _).trans (p x).symm)).length_eq

theorem split_count (P Q : U → Prop) :
    I.count (fun x => P x ∧ Q x) + I.count (fun x => P x ∧ ¬Q x) = I.count P := by
  unfold count mass
  rw [←total_add]
  apply total_congr
  intro x _
  by_cases q : Q x <;> simp [q]

theorem strict {P Q : U → Prop} (sub : ∀ x, P x → Q x)
    {u : U} (a : ¬P u) (b : Q u) : I.count P < I.count Q := by
  apply QOrder.total_strict _ (I.all u)
  · simp [a,b]
  · intro x _
    by_cases e : P x
    · simp [e,sub _ e]
    · simp [e]

theorem bins_mass (L : List N) (u : L.Nodup) (P : U → Prop) (f : U → N)
    (h : ∀ x, P x → f x ∈ L) :
    total (fun k => I.count (fun x => P x ∧ f x = k)) L = I.count P := by
  apply Nat.le_antisymm
  · unfold count mass
    rw [total_swap]
    apply total_le
    intro x _
    apply total_pick L u (fun _ => 1)
    · exact fun _ _ a b => a.2.symm.trans b.2
    · intro _ p; simp [p.1]
  · exact I.bins _ _ (fun x e => ⟨_,h x e,e,rfl⟩)

end Planar.QCircuit.Index

namespace Planar.QQuota
open Planar.QCircuit Planar.Credit
open scoped Classical

variable {U N : Type} {n H : Nat} (I : Index U n) (f : U → N)
  (keep : U → Prop) (k : N) {x y : U}

def Cap (I : Index U n) (f : U → N) (keep : U → Prop) (H : Nat) :=
  ∀ k, I.count (fun x => keep x ∧ f x = k) ≤ H

noncomputable def mass := I.count (fun x => f x = k)

noncomputable def list := I.select (fun x => keep x ∧ f x = k) ++
  I.select (fun x => ¬keep x ∧ f x = k)

theorem in_list (x : U) : x ∈ list I f keep k ↔ f x = k := by
  rw [list,List.mem_append,I.mem,I.mem]
  by_cases h : keep x <;> simp [h]

theorem unique : (list I f keep k).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨I.distinct _,I.distinct _,?_⟩
  rintro x p y q rfl
  exact ((I.mem _ _).mp q).1 ((I.mem _ _).mp p).1

theorem list_len : (list I f keep k).length = mass I f k :=
  (I.count_list (unique I f keep k) (in_list I f keep k)).symm

noncomputable def fill (I : Index U n) (f : U → N) (keep : U → Prop) (H : Nat) (x : U) :=
  x ∈ (list I f keep (f x)).take H

theorem take_count (H : Nat) : I.count (fun x => fill I f keep H x ∧ f x = k) =
    min H (mass I f k) := by
  have eq : ∀ x, x ∈ (list I f keep k).take H ↔ fill I f keep H x ∧ f x = k := by
    intro x
    constructor
    · intro p
      have e := (in_list I f keep k x).mp (List.take_subset _ _ p)
      exact ⟨by rwa [fill,e],e⟩
    · rintro ⟨h,rfl⟩;exact h
  rw [I.count_list (List.Nodup.sublist (List.take_sublist _ _) (unique I f keep k)) eq,
    List.length_take,list_len]

theorem fill_cap (H : Nat) : Cap I f (fill I f keep H) H :=
  fun k => by rw [take_count]; exact Nat.min_le_left ..

theorem contains (c : Cap I f keep H) (q : keep x) : fill I f keep H x := by
  have size : (I.select (fun y => keep y ∧ f y = f x)).length ≤ H := by rw [I.len];exact c _
  rw [fill,list,List.take_append,List.take_of_length_le size]
  exact List.mem_append.mpr (.inl ((I.mem _ _).mpr ⟨q,rfl⟩))

theorem all_small (h : mass I f (f x) ≤ H) : fill I f keep H x := by
  rw [←list_len I f keep (f x)] at h
  rw [fill,List.take_of_length_le h,in_list]

end Planar.QQuota
