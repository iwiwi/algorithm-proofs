module
public import Planar.SFlags

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit Credit
open scoped Classical

namespace Minimum
variable {A B : Type} {w : A → Nat} {m n : Nat} {x : A} {L : List A}

def fold (m : Nat) (w : A → Nat) : List A → Nat
  | [] => m
  | x::xs => min (w x) (fold m w xs)

theorem capped (m : Nat) (w : A → Nat) (L : List A) : fold m w L ≤ m := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.min_le_right ..) ih

theorem below (w : A → Nat) (m : Nat) (h : x ∈ L) : fold m w L ≤ w x := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.min_le_left ..
    exact Nat.le_trans (Nat.min_le_right ..) (ih h)

theorem limit (h : n ≤ m) (l : ∀ x ∈ L, n ≤ w x) : n ≤ fold m w L := by
  induction L with
  | nil => exact h
  | cons y ys ih =>
    have := l y List.mem_cons_self
    have := ih fun x a => l x (List.mem_cons_of_mem _ a)
    rw [fold];omega

theorem substitute {z : A → Nat} (h : ∀ x ∈ L, w x = z x) : fold m w L = fold m z L := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [fold,fold,h _ List.mem_cons_self,ih fun _ r => h _ (List.mem_cons_of_mem _ r)]

theorem attain : fold m w L = m ∨ ∃ x ∈ L, fold m w L = w x := by
  induction L with
  | nil => exact .inl rfl
  | cons y ys ih =>
    rw [fold]
    rcases Nat.le_total (w y) (fold m w ys) with q|q
    · exact .inr ⟨y,List.mem_cons_self,Nat.min_eq_left q⟩
    · rw [Nat.min_eq_right q]
      exact ih.imp_right (fun ⟨x,a,b⟩ => ⟨x,List.mem_cons_of_mem _ a,b⟩)

theorem compare {z : B → Nat} {R : List B} (h : ∀ x ∈ L, ∃ y ∈ R, z y ≤ w x) :
    fold m z R ≤ fold m w L := by
  apply limit (capped ..)
  intro x v;obtain ⟨y,q,k⟩ := h x v;exact Nat.le_trans (below _ _ q) k

theorem append (m : Nat) (w : A → Nat) (L T : List A) :
    fold m w (L++T) = min (fold m w L) (fold m w T) := by
  induction L with
  | nil => exact (Nat.min_eq_right (capped ..)).symm
  | cons y ys ih => rw [List.cons_append,fold,ih,fold,Nat.min_assoc]

theorem map (m : Nat) (f : A → B) (w : B → Nat) (L : List A) :
    fold m w (L.map f) = fold m (fun x => w (f x)) L := by
  induction L <;> simp_all [fold]

noncomputable def selected (m : Nat) (p : A → Prop) (w : A → Nat) (L : List A) :=
  fold m (fun x => if p x then w x else m) L

theorem selected_eq (m : Nat) (p : A → Prop) (w : A → Nat) (L : List A) :
    selected m p w L = fold m w (L.filter (fun x => decide (p x))) := by
  unfold selected
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [fold,List.filter_cons,ih]
    by_cases s : p x
    · rw [ite_eq_left s,ite_eq_left (decide_eq_true s),fold]
    · rw [ite_eq_right s,ite_eq_right (by simp [s]),Nat.min_eq_right (capped ..)]

end Minimum

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type} {m : I → Nat}
  {e w : ∀ i, A i → Nat} {L : ∀ i, List (A i)} {c : ∀ i, A i → Cell}

theorem reduceMin (k : G.Idx m) (l : G.Fast (fun i => seq (c i) (L i)))
    (w : ∀ i, A i → Nat)
    (u : (G.atItem L c).Idx (fun j => w j.i j.x)) :
    G.Paid (fun i => nat (Minimum.fold (m i) (w i) (L i))) (fun i => (L i).length) := by
  let v i l := nat (Minimum.fold (m i) (w i) l)
  apply foldLinear l v k.1
  have r := G.tail_access L c v
  have h : (G.withTail L c v).Idx (fun j => Minimum.fold (m j.i) (w j.i) j.xs) :=
    ⟨G.tail_code L c v,(k.2.use Item.i).mono (fun j => Minimum.capped ..)⟩
  exact ((u.pull r).min h).1

theorem Roster.low (a : G.Roster e L) (k : G.Idx m) (w : ∀ i, A i → Nat)
    (u : (G.atKey e L).Idx (fun j => w j.i j.x)) :
    G.Paid (fun i => nat (Minimum.fold (m i) (w i) (L i))) (fun i => (L i).length) :=
  reduceMin (L:=L) (c:=fun i x => nat (e i x)) k a.list w u

end Ctx
end Planar.SCPU
