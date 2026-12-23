module

public import Two.Select

@[expose] public section

variable {δ : Nat}

namespace Two

variable {α β : Type}

theorem flat_length (l : List α) (f : α → List β) :
    (l.flatMap f).length = charge l (fun x => (f x).length) := by
  induction l <;> simp [*]

theorem charge_mono {l s : List α} (d : l.Nodup) (e : ∀ x ∈ l, x ∈ s)
    (f : α → Nat) : charge l f ≤ charge s f := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (e x (.head _))
    obtain ⟨m,d⟩ := List.nodup_cons.mp d
    have z := ih d (s:=a++b) (by
      intro y n
      have u := e y (.tail _ n)
      have v : y ≠ x := fun w => m (w ▸ n)
      simpa [v] using u)
    simp only [charge_cat,charge_cons] at z ⊢
    omega

theorem charge_subset {l : List α} (p : α → Bool) (f : α → Nat) :
    charge l (fun x => if p x then f x else 0) = charge (l.filter p) f := by
  induction l with
  | nil => simp
  | cons x l ih => cases b : p x <;> simp [b,ih]

theorem charge_point {l : List α} (d : l.Nodup) (p : α → Bool) {y : α}
    (m : y ∈ l) (a : ∀ x ∈ l, p x = true ↔ x = y) (f : α → Nat) :
    charge l (fun x => if p x then f x else 0) = f y := by
  rw [charge_subset]
  have h : l.filter p = [y] := by
    have n : (l.filter p).Nodup := d.filter p
    have b : y ∈ l.filter p := List.mem_filter.mpr ⟨m,(a _ m).mpr rfl⟩
    have c : ∀ z ∈ l.filter p, z = y :=
      fun z g => (a z (List.mem_filter.mp g).1).mp (List.mem_filter.mp g).2
    have u : (l.filter p).length ≤ [y].length :=
      n.length_le_of_subset (fun {z} k => List.mem_singleton.mpr (c z k))
    obtain ⟨r,s,e⟩ := List.append_of_mem b
    rw [e] at u; simp at u
    rw [e,List.eq_nil_of_length_eq_zero (show r.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show s.length = 0 by omega)]; rfl
  simp [h]

namespace Machine

open Keys Cell

variable {I : Type} {D : Context I} {m : I → Nat}
  {l : I → List α} {f : I → α → List β} {v : I → α → Cell} {u : I → β → Cell}
  {P : I → Int} {d : I → Keys}

def Stream.pushAll {tail : I → List α} (r : Stream δ D m l v)
    (t : Work δ D m (fun i => serial (v i) (tail i))) :
    Work δ D m (fun i => serial (v i) ((l i).reverse ++ tail i)) := by
  let acc := fun i (p : List α) => serial (v i) (p.reverse ++ tail i)
  apply r.fold (acc:=acc) t
  exact ((foldEnv.item D l v acc).both (foldEnv.value D l v acc)).eq (by simp [acc])

def Stream.flat (s : Stream δ D m l v) (bill : I → α → Nat)
    (k : Budget D m (fun i => charge (l i) (bill i)))
    (le : ∀ i x, x ∈ l i → (f i x).length ≤ bill i x)
    (value : ∀ {J : Type} {E : Context J} {g : J → I}, Access E D g →
      ∀ {x : J → α}, (∀ j, x j ∈ l (g j)) → Fast δ E (fun j => v (g j) (x j)) →
        Stream δ E (fun j => bill (g j) (x j)) (fun j => f (g j) (x j)) (fun j => u (g j))) :
    Stream δ D m (fun i => (l i).flatMap (f i)) u := by
  let acc := fun i (p : List α) => serial (u i) (p.flatMap (f i)).reverse
  have r : Stream δ D m (fun i => ((l i).flatMap (f i)).reverse) u := by
    refine ⟨s.read.fold (acc:=acc) ((Fast.nil D).weaken s.read.pos) bill ?_ k,?_⟩
    · have a := Access.item D l v acc
      have z := value a (x:=Item.x) Item.mem (foldEnv.item ..)
      have t := z.pushAll (tail:=fun j => (j.l.flatMap (f j.i)).reverse)
        ((foldEnv.value D l v acc).weaken z.read.pos)
      exact t.eq (by simp [acc])
    · apply k.smaller; intro i; rw [List.length_reverse,flat_length]; exact charge_le (le i)
  simpa using r.reverse

end Machine
end Two
