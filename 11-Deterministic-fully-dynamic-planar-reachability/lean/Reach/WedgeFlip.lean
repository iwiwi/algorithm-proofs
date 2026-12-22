module
public import Reach.SliceTurn

@[expose] public section

/-! A plane edit specified at the logical darts. It can reverse
arbitrarily many uncut stars for no extra charge. Every listed
wedge contributes two endpoint marks, even if it reattaches in place. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

variable {p : Frame Y K E} {turn : Signal (Dart E)}
    {W : List (Wedge f.r p.r turn)} {R : PredV Nat} {N' : Signal (Dart E)}
    {k : Nat}

def endsOf {r s : Dart E → Dart E} {u : Signal (Dart E)}
    (W : List (Wedge r s u)) (x : Dart E) := ∃ w, w ∈ W ∧ x = w.last

theorem endsOf_budget {r s : Dart E → Dart E} {u : Signal (Dart E)}
    (W : List (Wedge r s u)) : Budget (endsOf W) W.length := by
  refine ⟨W.map Wedge.last,by simp,?_⟩
  rintro _ ⟨w,m,rfl⟩
  exact List.mem_map.mpr ⟨_,m,rfl⟩

theorem splice_wedges (i : Inject a)
    (all : coversWedges f.r p.r turn W)
    (same : ∀ x, turn x = turn (twin x))
    (bits : ∀ x, ¬R (a x) → M x = N' x ∧ M (twin x) = N' (twin x)) :
    Splice f p M N' a a (affected f a (endsOf W) R) turn := by
  apply Splice.byCuts (fun x _ _ => same x)
  · intro x y l m
    obtain rfl := i l
    exact ⟨rfl,bits _ m⟩
  intro x g
  have live : intactAt f.r p.r turn x := by
    rcases all x with h|⟨w,t,u⟩
    · exact h
    rcases List.mem_append.mp u with k|k
    · exact w.interior k
    exact (g ⟨_,t,List.mem_singleton.mp k⟩).elim
  exact ⟨live.1,fun _ => ⟨x,_,rfl,rfl,live.2⟩⟩

theorem wedge_changes (i : Inject a) (all : coversWedges f.r p.r turn W)
    (same : ∀ x, turn x = turn (twin x))
    (bits : ∀ x, ¬R (a x) → M x = N' x ∧ M (twin x) = N' (twin x))
    (cost : Budget R k) :
    ∃ D, Budget D (k+2*W.length) ∧
      Edit f.ends p.ends f.rot p.rot (f.dir M) (p.dir N') a a D turn :=
  ⟨_,mark_cost _ _ (endsOf_budget W) cost,
    (splice_wedges i all same bits).edit i i⟩

theorem flip_only (i : Inject a) (all : coversWedges f.r p.r turn W)
    (same : ∀ x, turn x = turn (twin x)) (M : Signal (Dart E)) :
    ∃ D, Budget D (2*W.length) ∧
      Edit f.ends p.ends f.rot p.rot (f.dir M) (p.dir M) a a D turn := by
  have k : Budget (fun _ : Nat => False) 0 := ⟨[],Nat.le_refl _,fun _ h => h.elim⟩
  simpa using wedge_changes (M := M) (N' := M) i all same (fun _ _ => ⟨rfl,rfl⟩) k

theorem arc_only (i : Inject a) (e : E)
    (bits : ∀ x, x.1 ≠ e → M x = N' x) :
    ∃ D, Budget D 2 ∧
      Edit f.ends f.ends f.rot f.rot (f.dir M) (f.dir N') a a D (fun _ => false) := by
  let R := fun v => ∃ c, a (e,c) = v
  have b : Budget R 2 := by
    refine ⟨[a (e,false),a (e,true)],Nat.le_refl _,?_⟩
    rintro _ ⟨t,rfl⟩; cases t <;> simp
  have z : coversWedges f.r f.r (fun _ => false) [] := fun _ => .inl ⟨rfl,rfl⟩
  apply wedge_changes (M := M) (N' := N') i z (fun _ => rfl) _ b
  intro x m
  have k : x.1 ≠ e := by
    intro eq; subst e; exact m ⟨x.2,rfl⟩
  exact ⟨bits x k,bits _ k⟩

end Reach.Ports
