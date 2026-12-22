module
public import Reach.RelayNetwork

@[expose] public section

/-! A common replacement theorem for every internal merge and the final frontier, expressed entirely on ordinary paths. -/
namespace Reach.Relay
open Alg Sweeps Signs Contours Promote Flux Tape
variable {X E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {A : X → Signal Nat} {D : PredV (Dart E)}
  {T U : PredV Nat} {G C Z : Rel Nat} {K : X → Rel Nat} {H : X → PredV Nat}
  {l : List Arc} {x y i j : Nat} {B : List Nat} {W : Mesh} {M : Hub.Wiring}

def land (p : Ends Nat E) (a : Signal Nat) (D : PredV (Dart E)) :=
  Weld.arcs p (internal p a) D

def cuts (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat) (D : PredV (Dart E)) :=
  land p a (Weld.spare p a A D)

theorem supported (p : Ends Nat E) (a D) : near (land p a D) (Weld.openSet a) := by
  rintro x y ⟨t,h,_,rfl,rfl⟩
  exact ⟨induced_ends p a t h,induced_ends p a (twin t) h⟩

theorem near_cuts (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat) (D) :
    near (cuts p a A D) (Weld.exposed p A) := by
  rintro x y ⟨t,_,⟨⟨_,h⟩,_⟩,rfl,rfl⟩
  exact ⟨fun i u => Bay.term.mpr ⟨t,⟨u,h i⟩,rfl⟩,
    fun i u => Bay.term.mpr ⟨twin t,⟨u,h i⟩,rfl⟩⟩

theorem split (z : Weld.Partition a A) (p : Ends Nat E) (D) :
    land p a D = add (cuts p a A D) (join (fun i => land p (A i) D)) := by
  funext x y; apply propext
  constructor
  · rintro ⟨t,h,b,rfl,rfl⟩
    by_cases q : ∃ i, internal p (A i) t.1 = true
    · obtain ⟨i,e⟩ := q
      exact .inr ⟨i,t,e,b,rfl,rfl⟩
    exact .inl ⟨t,h,⟨⟨h,fun i => Bool.eq_false_iff.mpr (fun e => q ⟨i,e⟩)⟩,b⟩,rfl,rfl⟩
  rintro (⟨t,h,b,r,s⟩|⟨i,t,h,b,r,s⟩)
  · exact ⟨t,h,b.2,r,s⟩
  exact ⟨t,Weld.inside (z.mono i) h,b,r,s⟩

structure Gates (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat)
    (T : PredV Nat) (H : X → PredV Nat) : Prop where
  src : ∀ x, T x → a x = true
  dst : ∀ i x, H i x → A i x = true
  exits : ∀ i x, Weld.front p (A i) x → H i x
  touch : ∀ i x, A i x = true → T x → H i x

variable {v : List Entry} {R : X → Entry}

theorem supply (z : Weld.Partition a A) (q : Weld.Even a) (g : Gates p a A T H)
    (w : ∀ e, e ∈ v ↔ ∃ i, R i = e) (t : Brush.present l = cuts p a A D)
    (h : ∀ i, relation (R i) = clip (land p (A i) D) (H i)) :
    SamePaths (land p a D) (network l v) T := by
  let U x := ∀ i, A i x = true → H i x
  have nt : near (cuts p a A D) U := by
    intro x y r
    obtain ⟨l,b⟩ := near_cuts p a A D x y r
    exact ⟨fun i e => g.exits i _ (l i e),fun i e => g.exits i _ (b i e)⟩
  have c : near (cuts p a A D) Sockets.real := by
    intro x y e
    obtain ⟨u,b⟩ := supported p a (Weld.spare p a A D) x y e
    exact ⟨q _ u,q _ b⟩
  have r (i) : near (relation (R i)) Sockets.real := by
    rw [h i]
    exact fun _ _ e => ⟨q _ (z.mono i _ (g.dst i _ e.1)),q _ (z.mono i _ (g.dst i _ e.2.1))⟩
  intro x y s u
  rw [computed w t c r (q _ (g.src _ s)) (q _ (g.src _ u)),funext h,split z p D]
  exact (ordinary nt (fun i => supported p (A i) D) z.apart (fun i _ l b => b i l)
    (fun i l => g.touch i _ l s) (fun i l => g.touch i _ l u)).symm

end Reach.Relay
