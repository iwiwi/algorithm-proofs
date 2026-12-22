module
public import Reach.StepsBound

@[expose] public section

/-! Guarded iteration on a proven invariant. The loop body can incur a state-dependent bill. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

abbrev State (P : I → X → Prop) := { z : I × X // P z.1 z.2 }

def UniformOn (Γ : Env I) (P : I → X → Prop) (F : I → X → Y) (c : I → X → Nat) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (u : J → X), Link Γ Δ π → Quick Δ u →
    (∀ j, P (π j) (u j)) → Makes Δ (fun j => F (π j) (u j)) (fun j => c (π j) (u j))

def Tiny (Γ : Env I) (P : I → X → Prop) (F : I → X → Y) :=
  UniformOn Γ P F (fun _ _ => 0)

variable {P : I → X → Prop} {cont : I → X → Bool} {advance : I → X → X}
  {out : I → X → Y} {cost left : I → X → Nat}

def BoundedOn (s : I → Nat) (P : I → X → Prop) :=
  bounded (fun j : State P => s j.val.1) (fun j => j.val.2)

structure Progress (P : I → X → Prop) (cont : I → X → Bool)
    (advance : I → X → X) (out : I → X → Y) (cost left : I → X → Nat) : Prop where
  more : ∀ i x, P i x → cont i x = true →
    P i (advance i x) ∧ out i (advance i x) = out i x ∧ cost i x + left i (advance i x) < left i x
  done : ∀ i x, P i x → cont i x = false → cost i x ≤ left i x

def Progress.step (h : Progress P cont advance out cost left) (j : State P) : Y ⊕ State P :=
  if t : cont j.val.1 j.val.2 then
    .inr ⟨(j.val.1,advance j.val.1 j.val.2),(h.more _ _ j.property t).1⟩
  else .inl (out j.val.1 j.val.2)

abbrev home (j : State P) := j.val.1
abbrev data (j : State P) := j.val.2

omit [Store X] [Store Y] in
theorem Progress.rank (h : Progress P cont advance out cost left) :
    Ranks home h.step (fun j => cost (home j) (data j))
      (fun j => left (home j) (data j)) (fun j => out (home j) (data j)) := by
  intro j
  cases e : cont (home j) (data j) with
  | false =>
    left; exact ⟨dite_eq_right (by exact Bool.eq_false_iff.mp e),h.done _ _ j.property e⟩
  | true =>
    obtain ⟨p,u,r⟩ := h.more _ _ j.property e
    exact .inr ⟨⟨(_,advance _ _),p⟩,dite_eq_left e,rfl,u,r⟩

theorem while_do
    (init : Quick Γ f) (small : BoundedOn Γ.size P) (started : ∀ i, P i (f i))
    (h : Progress P cont advance out cost left)
    (guarded : Tiny Γ P cont)
    (more : UniformOn Γ (fun i x => P i x ∧ cont i x = true) advance cost)
    (done : UniformOn Γ (fun i x => P i x ∧ cont i x = false) out cost)
    (limit : Soft Γ (fun i => left i (f i)) a)
    (eq : ∀ i, out i (f i) = g i) : Makes Γ g a := by
  let start (i : I) : State P := ⟨(i,f i),started i⟩
  apply iter_rank (start:=start) (π:=home) (u:=data) small (fun _ => rfl) (init.cost _) _
    h.rank limit eq
  intro K Ω ρ q v
  have b : Quick Ω (fun k => cont (home (ρ k)) (data (ρ k))) :=
    guarded _ _ _ q v (fun k => (ρ k).property)
  apply b.test
  · let C := fun k => cont (home (ρ k)) (data (ρ k)) = true
    have t := more _ _ _ (q.sub C) (v.on C) (fun k => ⟨(ρ k.val).property,k.property⟩)
    let ν (k : Subtype C) : State P :=
      ⟨(_,advance _ _),(h.more _ _ (ρ k.val).property k.property).1⟩
    exact (q.sub C).again (ν:=ν) t (fun k => dite_eq_left k.property) (fun _ => rfl) (fun _ => rfl)
  let C := fun k => cont (home (ρ k)) (data (ρ k)) = false
  have t := done _ _ _ (q.sub C) (v.on C) (fun k => ⟨(ρ k.val).property,k.property⟩)
  apply (((flag _ true).cost _).pair t).eq
  intro k
  simp only [Progress.step,show cont (ρ k.val).val.1 (ρ k.val).val.2 = false from k.property]
  rfl

end Reach.Alg
