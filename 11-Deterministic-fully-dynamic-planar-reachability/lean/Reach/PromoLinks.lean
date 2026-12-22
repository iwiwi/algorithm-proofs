module
public import Reach.PromoHeld

@[expose] public section

/-! A complete supplement with direct links for home pairs, both directions for both sides, and a canonical empty value. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

def opened (T : PredV Nat) (B : List Nat) := fun x => T x ∨ x ∈ B
def SamePaths (G : Rel Nat) (E : Wave.Arcs) (A : PredV Nat) :=
  ∀ x y, A x → A y → (Path (Wave.arc E) x y ↔ Path G x y)
structure View (G : Rel Nat) (c : Frame Nat) (T : PredV Nat) : Prop extends Fitted c T where
  forward : ∀ u, Facial G (c.port u) (c.len u)
  backward : ∀ u, Facial (Brush.rev G) (c.port u) (c.len u)

noncomputable section
def half (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :=
  Hub.plus (send E B (c.port false) (c.len false)) (send E B (c.port true) (c.len true))
def bridge (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :=
  Hub.plus (pathWire E B) (Hub.plus (half E B c) (Hub.reverse (half (invert E) B c)))
def blank : Hub.Wiring := ([],[])
def supplement (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :=
  if B.isEmpty then blank else bridge E B c
end

theorem sides (h : Fitted c T) :
    onSide (c.port false) (c.len false) y ∨ onSide (c.port true) (c.len true) y ↔ T y := by
  constructor
  · rintro (⟨i,l,rfl⟩|⟨i,l,rfl⟩)
    · exact (h.inside _ _ l).1
    exact (h.inside _ _ l).1
  intro e
  obtain ⟨b,f⟩ := h.back y e
  cases t : c.side y <;> rw [t] at b f
  · exact .inl ⟨_,b,f⟩
  exact .inr ⟨_,b,f⟩

theorem half_iff (h : Fitted c T) (q : ∀ u, Facial G (c.port u) (c.len u))
    (z : SamePaths G E (opened T B)) :
    Hub.link (half E B c) x y ↔ x ∈ B ∧ T y ∧ Path G x y := by
  have k (u) : Faithful G E B (c.port u) (c.len u) :=
    fun _ t _ l => z _ _ (.inr t) (.inl (h.inside u _ l).1)
  rw [half,Hub.link_plus,send_iff (q false) (k false),send_iff (q true) (k true),←sides h]
  grind

theorem rev_paths (z : SamePaths G E T) : SamePaths (Brush.rev G) (invert E) T := by
  intro x y h t
  rw [invert_eq,Brush.inverse,Brush.inverse]; exact z _ _ t h

def Additional (G : Rel Nat) (T : PredV Nat) (B : List Nat) (A : Hub.Wiring) :=
  ∀ x y, Hub.link A x y ↔ ((x ∈ B ∧ y ∈ B) ∨ (x ∈ B ∧ T y) ∨ (T x ∧ y ∈ B)) ∧ Path G x y

theorem supplement_ok (v : View G c T) (z : SamePaths G E (opened T B)) :
    Additional G T B (supplement E B c) := by
  intro x y
  rw [supplement]
  split
  · rename_i t
    simp [List.isEmpty_iff.mp t,blank,Hub.link]
  rw [bridge,Hub.link_plus,path_iff,Hub.link_plus,half_iff v.toFitted v.forward z,Hub.link_reverse,
    half_iff v.toFitted v.backward (rev_paths z),Brush.inverse]
  have b : x ∈ B → y ∈ B → (Path (Wave.arc E) x y ↔ Path G x y) :=
    fun u v => z _ _ (.inr u) (.inr v)
  grind

theorem supplement_nil (E c) : supplement E [] c = blank := rfl

end Reach.Promote
