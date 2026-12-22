module
public import Reach.WaveRun

@[expose] public section

/-! Uniform polylogarithmic lists, with both the evaluation bound and the number of entries checked. Only the latter is needed to unroll nested scans. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

theorem Soft.reindex {π : J → I} (v : Link Γ Δ π) (p : Soft Γ a b) :
    Soft Δ (fun j => a (π j)) (fun j => b (π j)) :=
  ⟨p.choose,fun j => by rw [v.size]; exact p.choose_spec _⟩

def TinyCost (Γ : Env I) (a : I → Nat) := Soft Γ a (fun _ => 0)

theorem TinyCost.fact (h : TinyCost Γ a) : ∃ c, ∀ i, a i ≤ factor (Γ.size i) c := by
  obtain ⟨c,q⟩ := h
  exact ⟨c,by simpa [bill] using q⟩

theorem tiny_of_factor (h : ∃ c, ∀ i, a i ≤ factor (Γ.size i) c) : TinyCost Γ a := by
  obtain ⟨c,q⟩ := h; exact ⟨c,by simpa [bill]⟩

theorem TinyCost.mul (h : TinyCost Γ a) (k : TinyCost Γ b) :
    TinyCost Γ (fun i => a i*b i) := by
  obtain ⟨c,q⟩ := h.fact
  obtain ⟨d,r⟩ := k.fact
  exact tiny_of_factor ⟨c+d,by
    intro i
    unfold factor; rw [Nat.pow_add]
    exact Nat.mul_le_mul (q i) (r i)⟩

theorem TinyCost.ofLe (h : TinyCost Γ a) (k : ∀ i, b i ≤ a i) : TinyCost Γ b :=
  Soft.weaken h k

theorem TinyCost.sum (h : TinyCost Γ a) (k : TinyCost Γ b) : TinyCost Γ (fun i => a i+b i) :=
  Soft.plus h k

theorem tinyConst (Γ : Env I) (x : Nat) : TinyCost Γ (fun _ => x) :=
  tiny_of_factor ⟨x,fun _ => Nat.le_of_lt (const_factor ..)⟩

theorem TinyCost.multiplied (h : TinyCost Γ a) (b : I → Nat) :
    Soft Γ (fun i => a i*b i) b :=
  ⟨h.fact.choose,fun i => Nat.mul_le_mul (h.fact.choose_spec i) (Nat.le_succ _)⟩

theorem TinyCost.word (h : TinyCost Γ a) : bounded Γ.size a := by
  obtain ⟨c,q⟩ := h.fact
  refine ⟨2*c+1,fun i => ?_⟩
  have k := Nat.log2_self_le (n:=Γ.size i+2) (by omega)
  have r := Nat.lt_two_pow_self (n:=(Γ.size i+2).log2)
  have u : 2*(Γ.size i+2) ≤ (Γ.size i+2)^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have l : log (Γ.size i) ≤ (Γ.size i+2)^2 := by unfold log Model.logScale; omega
  have v := Nat.pow_le_pow_left l c
  rw [←Nat.pow_mul] at v
  have e : a i ≤ words (Γ.size i) (2*c) := Nat.le_trans (q i) v
  have w := words_double (Γ.size i) (2*c)
  have p := words_pos (Γ.size i) (2*c)
  exact show a i < words (Γ.size i) (2*c+1) by omega

structure Few (Γ : Env I) (L : I → List X) : Prop where
  read : Quick Γ L
  count : TinyCost Γ (fun i => (L i).length)

theorem Few.get {π : J → I} (h : Few Γ L) (p : Link Γ Δ π) :
    Few Δ (fun j => L (π j)) := ⟨p.get h.read,Soft.reindex p h.count⟩

theorem Few.append {U : I → List X} (h : Few Γ L) (k : Few Γ U) :
    Few Γ (fun i => L i ++ U i) :=
  ⟨(h.read.append k.read).fast h.count,(h.count.sum k.count).ofLe (by intro i; simp)⟩

theorem Few.reverse (h : Few Γ L) : Few Γ (fun i => (L i).reverse) :=
  ⟨h.read.reverse.fast h.count,h.count.ofLe (by intro i; simp)⟩

theorem Few.length (h : Few Γ L) : Quick Γ (fun i => (L i).length) :=
  (h.read.length h.count.word).fast h.count

theorem Few.map {m : I → X → Y} (h : Few Γ L)
    (body : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Few Γ (fun i => (L i).map (m i)) :=
  ⟨(h.read.map body).fast h.count,h.count.ofLe (by intro i; simp)⟩

end Reach.Alg
