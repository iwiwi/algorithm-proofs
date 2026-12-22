module
public import Reach.PivotRun

@[expose] public section

/-! Running a common-budget routine once for each index in a short list. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {op : I → X → Y} {f : I → X → List Y}

theorem Few.thread (q : Few Γ L) (h : Each Γ L op (fun i _ => a i)) :
    Makes Γ (fun i => (L i).map (op i)) a :=
  (q.read.thread @h).slow ((q.count.times _).weaken (by intro i; simp only [tally_const,Nat.le_refl]))

theorem Few.collect (q : Few Γ L) (h : Each Γ L f (fun i _ => a i))
    (z : ∀ i, ∀ x ∈ L i, (f i x).length ≤ a i) :
    Makes Γ (fun i => (L i).flatMap (f i)) a :=
  (q.read.concatMap @h z).slow ((q.count.times _).weaken (by intro i; simp only [tally_const,Nat.le_refl]))

theorem Soft.bound (p : Soft Γ a b) (q : bounded Γ.size b) : bounded Γ.size a := by
  obtain ⟨c,t⟩ := p
  have r : TinyCost Γ (fun i => factor (Γ.size i) c) :=
    tiny_of_factor ⟨c,fun _ => Nat.le_refl _⟩
  exact (r.word.mul (q.add (bounded.constant _ 1))).le t

end Reach.Alg
