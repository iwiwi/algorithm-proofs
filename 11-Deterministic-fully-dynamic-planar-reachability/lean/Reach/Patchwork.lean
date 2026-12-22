module
public import Reach.Seam

@[expose] public section

/-! Assemble local physical voltages on a common edge carrier. Edge
labels for the children and links are disjoint. No implicit access to
an oracle for the voltage of the new map is required. -/
namespace Reach.Ribbons
open Flux Words Signs

variable {I H X F B E V : Type} {g : Trace I H X F B} {r : Route g}
  {u : Splice r E} {s : Signal (Sum B H)} {p : Ends V E}
  {L : List E} {U : PredV V}

structure Partition (u : Splice r E) (L : List E) where
  origin : E → Sum I B
  part : I → List E
  hidden : I → List (List E)
  link : ∀ b, origin (u.link b) = .inr b
  active : ∀ b, u.link b ∈ L
  old : ∀ i e, e ∈ part i → origin e = .inl i ∧ e ∈ L
  gap : ∀ x, u.gap x ⊆ part (g.owner (g.hole x))
  copied : ∀ f, u.padding f = [] ∨ ∃ i, u.padding f ∈ hidden i
  inside : ∀ i w, w ∈ hidden i → w ⊆ part i

variable {a : Partition u L} {z : I → Signal E}

def patches (a : Partition u L) (s : Signal (Sum B H)) (z : I → Signal E) : Signal E :=
  fun e => match a.origin e with
  | .inl i => z i e
  | .inr b => s (.inl b)

theorem old_patch (a : Partition u L) (s : Signal (Sum B H)) (z : I → Signal E)
    {i : I} {e : E} (m : e ∈ a.part i) : patches a s z e = z i e := by
  simp [patches,(a.old i _ m).1]

theorem long_patch (a : Partition u L) (s : Signal (Sum B H)) (z : I → Signal E) (b : B) :
    patches a s z (u.link b) = s (.inl b) := by simp [patches,a.link]

theorem old_respects {P : I → Net V} (s : Signal (Sum B H))
    (h : ∀ i, Respects (P i) (a.part i) p (z i)) (i : I) :
    Respects (P i) L p (patches a s z) := by
  intro x y e
  obtain ⟨w,m,j,k⟩ := h _ _ _ e
  exact ⟨w,(a.old _ _ m).2,j,k.trans (old_patch _ _ _ m).symm⟩

variable [DecidableEq X]

structure Painted (a : Partition u L) (s : Signal (Sum B H)) (i : I) (t : Signal E) : Prop where
  hidden : flat (a.hidden i) t
  gaps : ∀ x, g.owner (g.hole x) = i → parity (u.gap x) t =
    if g.last (g.hole x) = x then s (.inr (g.hole x)) else false

theorem paint (h : ∀ i, Painted a s i (z i)) : Local u s (patches a s z) := by
  refine ⟨long_patch _ _ _,?_,?_⟩
  · intro x
    exact (equal (fun _ m => old_patch a s z (a.gap x m))).trans ((h _).gaps x rfl)
  · intro f
    rcases a.copied f with n|⟨i,m⟩
    · rw [n]; rfl
    exact (equal (fun _ t => old_patch a s z (a.inside i _ m t))).trans ((h i).hidden _ m)

end Reach.Ribbons

namespace Reach.Ribbons
open Flux Words Signs
variable {V I B E : Type} {p : Ends V E} {link : B → E} {U : PredV V}
  {P Q : I → Net V} {A C : I → PredV V} {M : B → Rel V}
  {h : Signal B}

structure Attach (p : Ends V E) (link : B → E) (U : PredV V) (M : B → Rel V) : Prop where
  via : ∀ b x y, M b x y → joins p (link b) x y
  ends : ∀ b x y, M b x y → U x ∧ U y

def bridge (D : Rel V) (bit : Bool) : Net V :=
  fun x y => D x.1 y.1 ∧ (x.2 ^^ y.2) = bit

def parts (P : I → Net V) (M : B → Rel V) (h : Signal B) : Sum I B → Net V
  | .inl i => P i
  | .inr b => bridge (M b) (h b)

def areas (B : Type) (A : I → PredV V) (U : PredV V) : Sum I B → PredV V
  | .inl i => A i
  | .inr _ => U

def result (D : I → Rel V) (M : B → Rel V) := add (join D) (join M)

theorem assembled (P : I → Net V) (M : B → Rel V) (h : Signal B) :
    plain (join (parts P M h)) = result (fun i => plain (P i)) M := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a,b,i|j,e⟩
    · exact .inl ⟨i,a,b,e⟩
    · exact .inr ⟨j,e.1⟩
  · rintro (⟨i,a,b,e⟩|⟨j,m⟩)
    · exact ⟨a,b,.inl i,e⟩
    · exact ⟨false,h j,.inr j,m,Bool.false_xor _⟩

theorem bridge_sym (D : Rel V) (bit : Bool) : Sym (bridge D bit) := by
  intro x y e
  refine ⟨e.1,?_⟩
  rw [← e.2]
  simp [Signs.flip]

theorem exact_parts (c : ∀ i, Cert (P i) (Q i) U) (M : B → Rel V) (h : Signal B) :
    ∀ i, Cert (parts P M h i) (parts Q M h i) U := by
  rintro (i|b)
  · exact c i
  · exact ⟨bridge_sym _ _,bridge_sym _ _,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem parts_cover (h : Signal B) (m : Attach p link U M)
    (c : Cover P (fun i => liftSet (A i)) (liftSet U)) :
    Cover (parts P M h) (fun i => liftSet (areas B A U i)) (liftSet U) := by
  constructor
  · rintro (i|b) x y t
    · exact c.supported i x y t
    · exact m.ends b _ _ t.1
  · rintro (i|a) (j|b) x u v
    · exact (c.separated _ _ x u v).imp (congrArg _) id
    · exact .inr v
    · exact .inr u
    · exact .inr u

theorem parts_respect {L : List E} {t : Signal E}
    (m : Attach p link U M) (used : ∀ b, link b ∈ L)
    (eq : ∀ b, t (link b) = h b) (c : ∀ i, Respects (P i) L p t) :
    Respects (join (parts P M h)) L p t := by
  rintro x y ⟨i|b,e⟩
  · exact c i x y e
  · exact ⟨_,used b,m.via b _ _ e.1,e.2.trans (eq b).symm⟩

end Reach.Ribbons
