module

public import Coord.Scan

/-! # Simultaneous monotone terminal assignments -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {n S : Nat} {net : Net n} {l : List (Live n S)}
variable {c : Scope S} {a : Live n S} {x : World S} {y : Bits n}

theorem choose_block (ha : a.t.Safe c) (hn : (wires a).Nodup) :
    ∃ z : World S → Bits n, (∀ i, inc (fun x => z x i)) ∧
      ∀ x, a.t.ok x (z x a.w) (z x a.p) := by
  obtain ⟨w,p,A⟩ := a
  have hg := ha.good
  cases A with
  | free | null => exact ⟨fun _ _ => false,fun _ _ _ _ h => h,fun _ => trivial⟩
  | done Y =>
    change Good c false Y at hg
    exact ⟨fun x _ => Y x,fun _ => hg.rising,fun _ => rfl⟩
  | due h I =>
    change Good c h I.fire at hg
    refine ⟨fun x _ => sign h (I.fire x),fun _ => hg.phys.rising,fun x => ?_⟩
    simp only [Cell.ok,sign_sign]; exact Bool.le_refl _
  | pair h =>
    simp only [wires,Cell.face,Face.slots,List.nodup_cons,List.mem_singleton] at hn
    refine ⟨fun _ i => if i=w then h else !h,fun _ _ _ _ h => h,fun x => ?_⟩
    cases h <;> simp [Cell.ok,sign,Ne.symm hn.1]

theorem choose_all (h : ∀ a ∈ l, a.t.Safe c) (hn : (footprint l).Nodup) :
    ∃ z : World S → Bits n, (∀ i, inc (fun x => z x i)) ∧ ∀ x, Legal l x (z x) := by
  induction l with
  | nil => exact ⟨fun _ _ => false,fun _ _ _ _ h => h,fun _ _ ha => by cases ha⟩
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    rw [footprint,List.flatMap_cons] at hn
    obtain ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp hn
    obtain ⟨u,hu,hA⟩ := choose_block ha h₁
    obtain ⟨v,hv,hB⟩ := ih ht h₂
    let z : World S → Bits n := fun x i => if i ∈ wires a then u x i else v x i
    refine ⟨z,fun i => ?_,fun x => ?_⟩
    · by_cases hi : i ∈ wires a
      · simpa only [z,hi,↓reduceIte] using hu i
      · simpa only [z,hi,↓reduceIte] using hv i
    · have hea : ∀ i ∈ wires a, z x i = u x i := fun i hi => by simp only [z,hi,↓reduceIte]
      have heb : ∀ i ∈ footprint l, z x i = v x i := by
        intro i hi
        have h' : i ∉ wires a := fun he => h₃ _ he _ hi rfl
        simp only [z,h',↓reduceIte]
      exact List.forall_mem_cons.mpr
        ⟨(Cell.congr a hea).1 (hA x),((hB x).change heb).1⟩

theorem Legal.nonneg (h : Legal l x y) : 0 ≤ dues l y := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    exact Rat.add_nonneg (Cell.debt_bounds ha).1 (ih ht)

theorem extract {b : Change S → Rat} (hr : Reach net l b)
    (hn : (footprint l).Nodup) (h : ∀ a ∈ l, a.t.Safe c) :
    ∃ y x : World S → Bits n,
      (∀ ω, applyNet net (x ω) = y ω) ∧
      (∀ i, inc (fun ω => y ω i)) ∧
      (∀ ω, Legal l ω (y ω)) ∧
      ∀ d : Change S, V*n ≤
        E d.law (fun ω => (collisions net (x ω) : Rat)) + capital l d + b d := by
  obtain ⟨y,hi,hy⟩ := choose_all h hn
  obtain ⟨book,he,hb⟩ := hr
  have h₀ : ∀ ω, ∃ u, applyNet net u = y ω ∧ book ω ≤ (collisions net u : Rat) := by
    intro ω
    obtain ⟨u,hu,hc⟩ := he ω _ (hy ω)
    have := (hy ω).nonneg
    exact ⟨u,hu,by grind⟩
  let x := fun ω => Classical.choose (h₀ ω)
  have hx : ∀ ω, applyNet net (x ω) = y ω ∧ book ω ≤ (collisions net (x ω) : Rat) :=
    fun ω => Classical.choose_spec (h₀ ω)
  refine ⟨y,x,fun ω => (hx ω).1,hi,hy,fun d => ?_⟩
  have hm := expProd_mono d.law (fun i => (d.isLaw i).1)
    book (fun ω => (collisions net (x ω) : Rat)) (fun ω => (hx ω).2)
  have := hb d; unfold E at *; grind

end Coordinated
