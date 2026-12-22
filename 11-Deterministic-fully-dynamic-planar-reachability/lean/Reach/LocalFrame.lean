module
public import Reach.JobLoop

@[expose] public section

/-! Transport uniform algorithms to local frames. The context link supplies only a certified procedure for reading earlier parameters. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

structure Link (Γ : Env I) (Δ : Env J) (π : J → I) : Prop where
  size : ∀ j, Δ.size j = Γ.size (π j)
  prev : Quick Δ (fun j => Γ.input (π j))

variable {π : J → I} {ρ : K → J}

theorem Link.lift (u : Link Γ Δ π) (h : Makes Γ f a) :
    Makes Δ (fun j => f (π j)) (fun j => a (π j)) :=
  restrict _ u.size u.prev h

theorem Link.get (u : Link Γ Δ π) (h : Quick Γ f) :
    Quick Δ (fun j => f (π j)) := u.lift h

theorem Link.small (u : Link Γ Δ π) (h : bounded Γ.size f) :
    bounded Δ.size (fun j => f (π j)) := by
  obtain ⟨c,q⟩ := h
  exact ⟨c,fun j => by rw [u.size]; exact q (π j)⟩

theorem Link.compose (u : Link Γ Δ π) (v : Link Δ Ω ρ) :
    Link Γ Ω (fun k => π (ρ k)) :=
  ⟨fun k => (v.size k).trans (u.size (ρ k)),v.get u.prev⟩

theorem Link.same (Γ : Env I) : Link Γ Γ id := ⟨fun _ => rfl, identity _⟩

theorem Link.push (u : Link Γ Δ π) {v : J → X} (w : bounded Δ.size v) :
    Link Γ (Δ.ext w) π := ⟨u.size,u.prev.keep w⟩

theorem Link.sub (u : Link Γ Δ π) (P : PredV J) :
    Link Γ (Δ.on P) (fun j => π j.val) := ⟨fun j => u.size j.val,u.prev.on _⟩

theorem Link.under (Γ : Env I) (P : PredV I) :
    Link Γ (Γ.on P) Subtype.val := (Link.same _).sub P

theorem Link.extend (h : bounded Γ.size f) : Link Γ (Γ.ext h) id :=
  (Link.same _).push h

def slot (Γ : Env I) (π : J → I) {u : J → X} (small : bounded (Γ.size ∘ π) u) : Env J :=
  (Γ.atMap π).ext small

theorem Link.slot {u : J → X} (small : bounded (Γ.size ∘ π) u) :
    Link Γ (Alg.slot Γ π small) π :=
  ⟨fun _ => rfl,Ext.old (Γ:=Γ.atMap π) small⟩

theorem atSlot {u : J → X} (small : bounded (Γ.size ∘ π) u) :
    Quick (slot Γ π small) u :=
  Ext.last (Γ:=Γ.atMap π) small

theorem Makes.pack {v : I → X} (w : Makes Γ v a) :
    Makes Γ (fun i => Data.pair (Γ.input i) (put (v i))) a :=
  (((identity Γ).cost _).pair w).eq (fun _ => rfl)

theorem Quick.done (h : Quick Γ f) :
    Quick Γ (fun i => (true,put (f i))) :=
  ((flag _ true).pair h).eq (fun _ => rfl)

theorem Link.resume (u : Link Γ Δ π) {v : J → X} (h : Quick Δ v) :
    Quick Δ (fun j => (false,Data.pair (Γ.input (π j)) (put (v j)))) :=
  ((flag _ false).pair (u.prev.pair h)).eq (fun _ => rfl)

theorem Makes.join (h : Makes Γ f a)
    (t : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π →
      Quick Δ (fun j => f (π j)) → Makes Δ (fun j => g (π j)) (fun j => a (π j))) :
    Makes Γ g a :=
  h.letIn (t _ id (Link.extend h.bounded) (Ext.last h.bounded))

end Reach.Alg
