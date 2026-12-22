module
public import Reach.RailWorld

@[expose] public section

/-! Summing a uniform soft bound over a list. The same exponent applies to all positions including repeated keys. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {w u : I → X → Nat}

omit [Store X] in
theorem tally_bill (n c : Nat) (l : List X) (w u : X → Nat)
    (h : ∀ x ∈ l, w x ≤ bill n c (u x)) :
    tally w l ≤ (factor n c+1)*tally u l := by
  induction l with
  | nil => simp [tally_nil]
  | cons x l ih =>
    have q := ih (by intro y e; exact h _ (.tail _ e))
    have t := h x (.head _)
    rw [tally_cons,tally_cons]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,bill] at *
    omega

theorem Soft.tally (q : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x →
      Soft Δ (fun j => w (π j) (x j)) (fun j => u (π j) (x j))) :
    Soft Γ (fun i => Alg.tally (w i) (L i)) (fun i => Alg.tally (u i) (L i)) := by
  let P := {z : I × X // z.2 ∈ L z.1}
  let π : P → I := fun z => z.val.1
  let x : P → X := fun z => z.val.2
  have s : bounded (Γ.size ∘ π) x := (q.bound.reindex π).mem (fun z => z.property)
  obtain ⟨c,v⟩ := h _ π x (Link.slot s) (fun z => z.property) (atSlot s)
  have t : TinyCost Γ (fun i => factor (Γ.size i) c) :=
    tiny_of_factor ⟨c,fun _ => Nat.le_refl _⟩
  exact ((t.sum (tinyConst Γ 1)).multiplied _).weaken
    fun i => tally_bill _ _ _ _ _ (fun y m => v ⟨(i,y),m⟩)

theorem Soft.few (q : Few Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x →
      Soft Δ (fun j => w (π j) (x j)) (fun j => a (π j))) :
    Soft Γ (fun i => Alg.tally (w i) (L i)) a :=
  (Soft.tally (u:=fun i _ => a i) q.read h).chain
    ((q.count.times a).weaken (by intro; simp only [tally_const,Nat.le_refl]))

theorem Soft.boost (q : Soft Γ a b) (h : ∀ i, b i ≤ m i) : Soft Γ a m :=
  q.chain (Soft.point (fun i => Nat.le_succ_of_le (h i)))

theorem Soft.constant (Γ : Env I) (k : Nat) (b : I → Nat) : Soft Γ (fun _ => k) b :=
  Soft.chain (tinyConst Γ k) (Soft.nonnegative Γ b)

theorem Soft.scale (q : Soft Γ a b) (k : Nat) : Soft Γ (fun i => k*a i) b :=
  ((tinyConst Γ k).multiplied a).chain q

end Reach.Alg
