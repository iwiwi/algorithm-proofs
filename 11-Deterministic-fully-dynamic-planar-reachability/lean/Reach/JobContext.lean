module
public import Reach.UniformJob

@[expose] public section

/-! Access to the current frame, reindexing, and composition with saved intermediate values. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem Makes.first {f : I → X × Y} (h : Makes Γ f a) : Makes Γ (fun i => (f i).1) a :=
  h.proj (p:=.fst) (fun _ => .fst)

theorem Makes.second {f : I → X × Y} (h : Makes Γ f a) : Makes Γ (fun i => (f i).2) a :=
  h.proj (p:=.snd) (fun _ => .snd)

theorem Quick.cost (h : Quick Γ f) (a : I → Nat) : Makes Γ f a :=
  Makes.relax h (fun _ => Nat.zero_le _)

theorem Quick.bound (h : Quick Γ f) : Alg.bounded Γ.size f := Makes.bounded h

theorem Quick.reindex (h : Quick Γ f) (u : J → I) :
    Quick (Γ.atMap u) (fun j => f (u j)) := Makes.reindex h u

theorem Quick.on (h : Quick Γ f) (P : PredV I) :
    Quick (Γ.on P) (fun i => f i.val) := Makes.on h P

theorem Quick.congr (h : Quick Γ f) {g : I → X} (e : ∀ i, f i=g i) : Quick Γ g :=
  Makes.congr h e

theorem Quick.eq (h : Quick Γ f) (e : ∀ i, put (f i) = put (g i)) : Quick Γ g :=
  Makes.eq h e

theorem Quick.pair (h : Quick Γ f) (t : Quick Γ g) :
    Quick Γ (fun i => (f i,g i)) := Makes.pair h t

theorem Quick.first {f : I → X × Y} (h : Quick Γ f) : Quick Γ (fun i => (f i).1) :=
  Makes.first h

theorem Quick.second {f : I → X × Y} (h : Quick Γ f) : Quick Γ (fun i => (f i).2) :=
  Makes.second h

theorem Makes.bind {Δ : Env I} (u : Makes Γ Δ.input a)
    (n : ∀ i, Δ.size i = Γ.size i) (h : Makes Δ f a) : Makes Γ f a := by
  obtain ⟨p,c,w⟩ := h
  apply u.follow p
  refine ⟨c,fun i => ?_⟩
  rw [←n i]
  exact w i

theorem Quick.bind {Δ : Env I} (u : Quick Γ Δ.input)
    (n : ∀ i, Δ.size i = Γ.size i) (h : Quick Δ f) : Quick Γ f :=
  Makes.bind u n h

theorem Ext.last (h : Alg.bounded Γ.size f) : Quick (Γ.ext h) f :=
  Makes.proj (identity _) (p:=.snd) (fun _ => .snd)

theorem Ext.old (h : Alg.bounded Γ.size f) : Quick (Γ.ext h) Γ.input :=
  Makes.proj (identity _) (p:=.fst) (fun _ => .fst)

theorem Quick.keep (u : Quick Γ f) (h : Alg.bounded Γ.size g) : Quick (Γ.ext h) f :=
  Quick.bind (Ext.old h) (fun _ => rfl) u

theorem Makes.keep (u : Makes Γ f a) (h : Alg.bounded Γ.size g) : Makes (Γ.ext h) f a :=
  Makes.bind ((Ext.old h).cost _) (fun _ => rfl) u

theorem Makes.letIn (h : Makes Γ f a) (t : Makes (Γ.ext h.bounded) g a) : Makes Γ g a :=
  Makes.bind (Δ:=Γ.ext h.bounded) ((((identity Γ).cost _).pair h).eq (fun _ => rfl)) (fun _ => rfl) t

theorem constant (Γ : Env I) (x : Nat) : Quick Γ (fun _ => x) :=
  ⟨.lit x,x,fun _ => ⟨_,.lit (const_words _ _),bill_pos ..⟩⟩

theorem flag (Γ : Env I) (x : Bool) : Quick Γ (fun _ => x) :=
  (constant Γ (if x then 1 else 0)).eq (fun _ => rfl)

theorem pair0 (Γ : Env I) : Quick Γ (fun _ => ((0:Nat),(0:Nat))) :=
  (constant Γ 0).pair (constant Γ 0)

theorem empty (Γ : Env I) : Quick Γ (fun _ => ([] : List X)) :=
  (pair0 Γ).eq (fun _ => rfl)

theorem missing (Γ : Env I) : Quick Γ (fun _ => (none : Option X)) :=
  (pair0 Γ).eq (fun _ => rfl)

theorem Quick.some (h : Quick Γ f) : Quick Γ (fun i => some (f i)) :=
  ((constant Γ 1).pair h).eq (fun _ => rfl)

theorem Quick.cons {g : I → List X} (h : Quick Γ f) (u : Quick Γ g) :
    Quick Γ (fun i => f i :: g i) :=
  ((constant Γ 1).pair (h.pair u)).eq (fun _ => rfl)

end Reach.Alg
