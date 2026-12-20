module

public import Coord.Cell

/-! # Local play on two ports including both partners -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplineCore

variable {S : Nat} {c : Scope S} {o : Bool} {μ : Law S}

def Uniform (μ : Law S) (l : List (Fin S)) : Prop := ∀ i ∈ l, μ i = unifLaw

theorem Uniform.append {a b : List (Fin S)} :
    Uniform μ (a++b) ↔ Uniform μ a ∧ Uniform μ b := by
  simp only [Uniform,List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem Uniform.cons {a : Fin S} {b : List (Fin S)} :
    Uniform μ (a::b) ↔ μ a = unifLaw ∧ Uniform μ b := by
  simp only [Uniform,List.mem_cons]
  exact ⟨fun h => ⟨h a (.inl rfl),fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (fun hi => hi ▸ h.1) (h.2 i)⟩

theorem Uniform.one {a : Fin S} : Uniform μ [a] ↔ μ a = unifLaw :=
  ⟨fun h => h _ (List.mem_singleton_self _),fun h => Uniform.cons.mpr ⟨h,fun _ hi => by cases hi⟩⟩

def ε : Rat := 1/1000000000

def Bounded (b : Amount S) (k : Rat) : Prop := ∀ x, -k ≤ b x ∧ b x ≤ k

/-- p,q are arbitrary at a port with no partner. The null output there
ignores its argument, has no debt and contributes no credit. -/
def Extend (A B L U D F : Cell S) (b : Amount S) : Prop :=
  ∀ x l u p q, L.ok x l u → U.ok x u l → D.ok x p p → F.ok x q q →
    ∃ a b', A.ok x a p ∧ B.ok x b' q ∧ l = (a && b') ∧ u = (a || b') ∧
      b x + L.debt l u + U.debt u l + D.debt p p + F.debt q q ≤
        indBool (a != b') + A.debt a p + B.debt b' q

def Covers (A B L U D F : Cell S) (b : Amount S) (μ : Law S) (z : Rat) : Prop :=
  A.price μ + B.price μ ≤ E μ b + L.price μ + U.price μ + D.price μ + F.price μ + z

def Play (A B L U D F : Cell S) (l : List (Fin S)) (z : Rat := ε) : Prop :=
  ∃ b : Amount S, Extend A B L U D F b ∧ Bounded b 20 ∧
    ∀ {μ : Law S}, IsLaw μ → Uniform μ l → Covers A B L U D F b μ z

theorem Play.exchange {A B L U D F : Cell S} {l : List (Fin S)} {z : Rat}
    (h : Play A B L U D F l z) : Play B A L U F D l z := by
  obtain ⟨b,he,hb,hp⟩ := h
  refine ⟨b,?_,hb,?_⟩
  · intro x m v p q hl hu hf hd
    obtain ⟨a,d,ha,hd',hl',hu',hz⟩ := he x m v q p hl hu hd hf
    refine ⟨d,a,hd',ha,hl'.trans (Bool.and_comm ..),hu'.trans (Bool.or_comm ..),?_⟩
    have eq : (a != d) = (d != a) := by cases d <;> cases a <;> rfl
    rw [eq] at hz; grind
  · intro μ hm hw; have := hp hm hw; unfold Covers at *; grind

theorem Play.enlarge {A B L U D F : Cell S} {l l' : List (Fin S)} {z : Rat}
    (h : Play A B L U D F l z) (hle : ∀ i ∈ l, i ∈ l') : Play A B L U D F l' z := by
  obtain ⟨b,he,hb,hp⟩ := h
  exact ⟨b,he,hb,fun hm hw => hp hm (fun i hi => hw i (hle i hi))⟩

theorem E_unit (hm : IsLaw μ) {u : Amount S} (hu : ∀ x, unit (u x)) : unit (E μ u) := by
  have ha := expProd_mono μ (fun i => (hm i).1) (fun _ => 0) u (fun x => (hu x).1)
  have hb := expProd_mono μ (fun i => (hm i).1) u (fun _ => 1) (fun x => (hu x).2)
  rw [expProd_const μ hm] at ha hb
  exact ⟨ha,hb⟩

theorem Near.price {p q : Rat} (hn : Near p q) (hp : unit p) (hq : unit q) :
    SplineCore.h q ≤ SplineCore.h p + 64*grain := by
  have := hn.h hp hq
  unfold Rat.abs at this; grind

theorem Near.credit {p q : Rat} (hn : Near p q) (hp : unit p) (hq : unit q) (j : Role) :
    j.credit q ≤ j.credit p + 2112*grain := by
  have := j.credit_lip hp hq
  unfold Near at hn; unfold Rat.abs at this; grind

theorem E_same (hm : IsLaw μ) (v : Rat) : E μ (fun _ => v) = v := expProd_const μ hm _

theorem bit_and_zero {a b : Bool} (ha : a ≤ b) : (a && b) = a := by
  cases a <;> cases b <;> revert ha <;> decide +kernel

theorem bit_or_one {a b : Bool} (ha : a ≤ b) : (a || b) = b := by
  cases a <;> cases b <;> revert ha <;> decide +kernel

theorem diff_le {a b : Bool} (ha : a ≤ b) :
    indBool (a != b) = indBool b - indBool a := by
  rw [diff_sum,bit_and_zero ha,bit_or_one ha]

theorem diff_ge {a b : Bool} (ha : b ≤ a) :
    indBool (a != b) = indBool a - indBool b := by
  rw [diff_sum,Bool.and_comm,Bool.or_comm,bit_and_zero ha,bit_or_one ha]

theorem inv_bit (a : Bool) : sign true a = !a := rfl
theorem id_bit (a : Bool) : sign false a = a := rfl

end Coordinated
