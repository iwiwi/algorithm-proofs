module
public import Reach.JobWord

@[expose] public section

/-! Branching on tags with uniform code for both sides. Projections from nonempty list and optional fields. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem Quick.condNat (h : Quick Γ a) (k : Quick Γ b)
    (p : Quick (Γ.on (fun i => a i ≤ b i)) (fun i => f i.val))
    (q : Quick (Γ.on (fun i => ¬a i ≤ b i)) (fun i => f i.val)) :
    Quick Γ f := h.leCases k p q

theorem Quick.ifLe {g : I → X} (h : Quick Γ a) (k : Quick Γ b)
    (p : Quick Γ f) (q : Quick Γ g) :
    Quick Γ (fun i => if a i ≤ b i then f i else g i) :=
  h.condNat k ((p.on _).congr (fun i => (ite_eq_left i.property).symm))
    ((q.on _).congr (fun i => (ite_eq_right i.property).symm))

theorem Quick.le (h : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun i => decide (a i ≤ b i)) :=
  (h.ifLe k (flag Γ true) (flag Γ false)).congr (fun i => by split <;> simp_all)

theorem Quick.sub (h : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun i => a i - b i) := by
  apply k.condNat h
  · exact (h.on _).diff (k.on _) (fun i => i.property)
  exact (constant _ 0).congr (fun i => (Nat.sub_eq_zero_of_le
    (Nat.le_of_not_ge i.property)).symm)

theorem Makes.copy {Δ : Env I} (h : Makes Γ f a)
    (e : Quick Δ Γ.input) (s : ∀ i, Γ.size i = Δ.size i) : Makes Δ f a :=
  Makes.bind (e.cost _) s h

theorem restrict (π : J → I) (s : ∀ j, Δ.size j = Γ.size (π j))
    (e : Quick Δ (fun j => Γ.input (π j)))
    (t : Makes Γ f a) : Makes Δ (fun j => f (π j)) (fun j => a (π j)) :=
  (t.reindex π).copy e (fun j => (s j).symm)

theorem mapOn {P : PredV I} (π : J → I) (s : ∀ j, Δ.size j = Γ.size (π j))
    (e : Quick Δ (fun j => Γ.input (π j))) (k : ∀ j, P (π j))
    (t : Makes (Γ.on P) (fun i => f i.val) (fun i => a i.val)) :
    Makes Δ (fun j => f (π j)) (fun j => a (π j)) :=
  restrict (Γ:=Γ.on P) (fun j => ⟨_,k j⟩) s e t

theorem Quick.test {v : I → Bool} (h : Quick Γ v)
    (p : Makes (Γ.on (fun i => v i=true)) (fun i => f i.val) (fun i => m i.val))
    (q : Makes (Γ.on (fun i => v i=false)) (fun i => f i.val) (fun i => m i.val)) :
    Makes Γ f m := by
  have w : Quick Γ (fun i => if v i then 1 else 0) := h.eq (fun _ => rfl)
  apply (constant Γ 1).leCases w
  · exact mapOn (Γ:=Γ) Subtype.val (fun _ => rfl) (identity _)
      (fun i => by have := i.property; split at this <;> simp_all) p
  exact mapOn (Γ:=Γ) Subtype.val (fun _ => rfl) (identity _)
    (fun i => by have := i.property; split at this <;> simp_all) q

variable {v : I → Bool} {u : I → List X}

theorem Quick.ifTrue {g : I → X} (h : Quick Γ v) (p : Quick Γ f) (q : Quick Γ g) :
    Quick Γ (fun i => if v i then f i else g i) :=
  h.test ((p.on _).congr (fun i => (ite_eq_left i.property).symm))
    ((q.on _).congr (fun i => by simp [i.property]))

theorem Quick.isEmpty (h : Quick Γ u) : Quick Γ (fun i => (u i).isEmpty) := by
  have k : Quick Γ (fun i => if (u i).isEmpty then 0 else 1) := by
    apply Makes.proj h (p:=.fst)
    intro i; cases u i <;> exact .fst
  exact (k.le (constant _ 0)).congr (fun i => by cases u i <;> rfl)

theorem Quick.uncons {g' : I → List X} (h : Quick Γ u) (eq : ∀ i, u i = f i :: g' i) :
    Quick Γ (fun i => (f i,g' i)) := by
  apply Makes.proj h (p:=.snd)
  intro i; rw [eq]; exact .snd

theorem Quick.isSome {v : I → Option X} (h : Quick Γ v) :
    Quick Γ (fun i => (v i).isSome) := by
  apply Makes.proj h (p:=.fst)
  intro i; cases v i <;> exact .fst

theorem Quick.unwrap {v : I → Option X} (h : Quick Γ v) (e : ∀ i, v i = Option.some (f i)) :
    Quick Γ f := by
  apply Makes.proj h (p:=.snd)
  intro i; rw [e]; exact .snd

end Reach.Alg
