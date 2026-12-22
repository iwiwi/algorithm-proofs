module
public import Reach.TreeValues

@[expose] public section

/-! Lookup traverses a single chain of binary children. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {T S : I → Tree X} {A : I → Option X} {d : I → Bool} {L : I → List Bool}

theorem Quick.optionCases (q : Quick Γ A)
    (no : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π → (∀ j, A (π j) = none) →
      Makes Δ (fun j => g (π j)) (fun j => a (π j)))
    (yes : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, A (π j) = Option.some (x j)) → Quick Δ x →
      Makes Δ (fun j => g (π j)) (fun j => a (π j))) : Makes Γ g a := by
  apply q.isSome.test
  · let P := fun i => (A i).isSome = true
    have ex : ∀ j : Subtype P, ∃ x, A j.val = Option.some x := fun j => Option.isSome_iff_exists.mp j.property
    obtain ⟨x,e⟩ := Classical.axiomOfChoice ex
    exact yes _ _ x (Link.under _ _) e ((q.on P).unwrap e)
  exact no _ _ (Link.under _ _) (fun j => by
    have e := j.property; cases h : A j.val <;> simp_all)

theorem Quick.getD (q : Quick Γ A) (v : Quick Γ f) :
    Quick Γ (fun i => (A i).getD (f i)) := by
  apply q.optionCases
  · intro J Δ π h e; exact (h.get v).congr (by intro j; rw [e]; rfl)
  intro J Δ π x h e k; exact k.congr (by intro j; rw [e]; rfl)

theorem leaf (Γ : Env I) : Quick Γ (fun _ => (Tree.tip : Tree X)) :=
  ((missing (X:=X) Γ).pair (missing (X:=Data) Γ)).eq (fun _ => rfl)

theorem Quick.node (q : Quick Γ A) (s : Quick Γ S) (t : Quick Γ T) :
    Quick Γ (fun i => Tree.node (A i) (S i) (T i)) :=
  (q.pair (s.pair t).some).eq (fun _ => rfl)

theorem Quick.fields (q : Quick Γ T) : Quick Γ (fun i => ((T i).value,(T i).optKids)) :=
  q.eq (fun _ => Tree.put_fields _)

theorem Quick.kids (q : Quick Γ T) : Quick Γ (fun i => (T i).kids) :=
  (q.fields.second.getD ((leaf _).pair (leaf _))).congr (fun _ => (Tree.kid_cases _).symm)

theorem Quick.bit (q : Quick Γ T) (v : Quick Γ d) :
    Quick Γ (fun i => (T i).atBit (d i)) :=
  (v.ifTrue q.kids.second q.kids.first).congr (by intro i; cases d i <;> rfl)

theorem Quick.subtree (q : Quick Γ T) (v : Quick Γ L) :
    Makes Γ (fun i => (T i).sub (L i)) (fun i => (L i).length) := by
  let val (i : I) (p : List Bool) := (T i).sub p
  obtain ⟨c,r⟩ := q.bound
  apply quick_scan (val:=val) v ⟨c,fun j => Tree.valid_sub (r j.home) j.pre⟩ q
  intro J Δ π p x l s e t k
  exact (t.bit k).congr (fun _ => (Tree.sub_snoc ..).symm)

theorem Quick.get (q : Quick Γ T) (v : Quick Γ a) : Quick Γ (fun i => (T i).get (a i)) :=
  ((q.subtree v.digits).fast (short_digits v.bound)).fields.first

theorem Quick.lookup (q : Quick Γ T) (v : Quick Γ a) (u : Quick Γ f) :
    Quick Γ (fun i => ((T i).get (a i)).getD (f i)) := (q.get v).getD u

end Reach.Alg
