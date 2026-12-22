module
public import Reach.RailNames

@[expose] public section

/-! The region in the numerical vertex space contains exactly the original centers of the block and their adjacent subdividing vertices. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

noncomputable def zone (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (a : Signal V) :
    Signal Nat := by
  classical
  exact fun n => decide (∃ z, name v j z = n ∧ area p a z = true)

theorem in_zone : zone p v j a n = true ↔ ∃ z, name v j z = n ∧ area p a z = true := by
  simp [zone]

theorem at_point (h : Inject v) (q : Inject j) (a : Signal V) (z : Point V E) :
    zone p v j a (name v j z) = area p a z := by
  apply Bool.eq_iff_iff.mpr
  rw [in_zone]
  exact ⟨fun ⟨x,m,t⟩ => names h q m ▸ t,fun m => ⟨z,rfl,m⟩⟩

theorem zones (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (a : Signal V) :
    Weld.Even (zone p v j a) := by
  intro x m; obtain ⟨z,rfl,_⟩ := in_zone.mp m
  exact even_name _ _ _

theorem part {A : X → Signal V} (h : Inject v) (q : Inject j)
    (e : ∀ i x, A i x = true → a x = true)
    (t : ∀ i k x, A i x = true → A k x = true → i = k) :
    Weld.Partition (zone p v j a) (fun i => zone p v j (A i)) := by
  constructor
  · intro i x m
    obtain ⟨z,rfl,l⟩ := in_zone.mp m
    exact in_zone.mpr ⟨_,rfl,e i _ l⟩
  intro i k x b c
  obtain ⟨z,rfl,l⟩ := in_zone.mp b
  rw [at_point h q] at c
  exact t i k _ l c

noncomputable def keep (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (a : Signal V) :=
  internal (graph p v j) (zone p v j a)
noncomputable def row (p : Ends V E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (a : Signal V) :=
  Bay.form (graph p v j) (rot r) (keep p v j a) (edge u j) (dart j)

theorem kept (h : Inject v) (q : Inject j) :
    keep p v j a = internal (Thirds.ends p) (area p a) :=
  internal_tag (at_point h q a)

theorem at_dart (h : Inject v) (q : Inject j) (a : Signal V) (x : Dart (Rail E)) :
    zone p v j a (site (graph p v j) x) = area p a (site (Thirds.ends p) x) := by
  rw [graph,relabeled,at_point h q]

theorem kept_spoke (h : Inject v) (q : Inject j) (w : Dart E) :
    keep p v j a (.inl w) = a (site p w) := by
  simp [kept h q,internal,Thirds.ends,area,owner]

theorem kept_link (h : Inject v) (q : Inject j) (w : Dart E) :
    keep p v j a (.inr w.1) = (a (site p w) && a (site p (twin w))) := by
  rcases w with ⟨e,b⟩
  cases b <;> simp [kept h q,internal,Thirds.ends,area,owner,site,twin,Bool.and_comm]

end Reach.Rails
