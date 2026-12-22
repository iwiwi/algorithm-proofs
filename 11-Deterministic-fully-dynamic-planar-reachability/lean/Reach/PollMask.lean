module
public import Reach.PollMap

@[expose] public section

/-! Three sets suffice to answer the switch tests. The first two are constructed in preprocessing, the last one from the short journal. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Flux Tape Thirds
variable {c : Apex.Shape g} {D : Rails.Bank} {Z : Rails.Overlay}

def key (e : DF.Call) := pair 2 (Wheel.spoke (DF.addr e))
def banned (L : List Cmd) :=
  (L.filter fun u => decide (u.1 ≠ 3)).map (fun u => key u.2)
def stamp (A : Arcs) := A.map key
def mask (g : Source) (L : List Cmd) (w : Nat) :=
  !Brush.marks (stamp (Apex.augmented g)) w ||
    (Brush.marks (stamp g.raw) w && !Brush.marks (banned L) w)

theorem key_inj : Inject key :=
  fun {_ _} e => Wheel.addr_inj (pair_inj (pair_inj e).2).2

theorem stamp_eq : key e ∈ stamp A ↔ e ∈ A := by
  rw [stamp,List.mem_map]
  exact ⟨fun ⟨_,m,h⟩ => (key_inj h) ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem banned_eq : key e ∈ banned L ↔ struck L e := by
  rw [banned,List.mem_map]
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨u,⟨m,h⟩,k⟩ => ⟨u,m,h,key_inj k⟩,
    fun ⟨u,m,h,k⟩ => ⟨u,⟨m,h⟩,congrArg key k⟩⟩

theorem mask_key (t : e ∈ Apex.augmented g) :
    mask g L (key e) = true ↔ still g.raw L e.1 e.2 := by
  have h : Brush.marks (stamp (Apex.augmented g)) (key e) = true :=
    Brush.marked.mpr (stamp_eq.mpr t)
  simp [mask,h,← Bool.not_eq_true,Brush.marked,stamp_eq,banned_eq,still]

theorem by_default (w : Nat) (h : ∀ i, w ≠ pair 2 (Wheel.spoke i)) :
    mask g L w = true := by
  have e : Brush.marks (stamp (Apex.augmented g)) w ≠ true := by
    intro t
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (Brush.marked.mp t)
    exact h _ rfl
  rw [ne_eq,Bool.not_eq_true] at e
  simp [mask,e]

open Classical
def allowed (c : Apex.Shape g) (L : List Cmd) (z : Dart c.E) :=
  decide (still g.raw L (c.v (site c.f.p z)) (c.v (site c.f.p (twin z))))

theorem direction (c : Apex.Shape g) (L) (z : Dart c.E) :
    allowed c L z = true ↔ still g.raw L (c.v (site c.f.p z)) (c.v (site c.f.p (twin z))) :=
  by simp only [allowed,decide_eq_true_eq]

theorem central (c : Apex.Shape g) (L) (w : Dart c.f.Edge) :
    mask g L (pair 2 (Wheel.name c.f w)) = true ↔ c.f.dir (allowed c L) w = true := by
  rcases c.f.darts w with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · change mask g L (pair 2 (Wheel.spoke (c.f.rank z))) = true ↔ allowed c L z = true
    rw [c.proof.exact_rank,direction]
    exact mask_key ((c.proof.image _).mpr ⟨z,rfl⟩)
  · exact iff_of_true (by_default _ (by simp [Ports.Frame.front,Wheel.name,Wheel.forward,
      Wheel.spoke,pair_iff])) rfl
  exact iff_of_true (by_default _ (by simp [Ports.Frame.back,Wheel.name,Wheel.backward,
    Wheel.spoke,pair_iff])) rfl

theorem switched_on (c : Apex.Shape g) (L) :
    Weld.Enabled (Rails.dart (Wheel.name c.f))
      (Rails.switched (c.f.dir (allowed c L))) (mask g L) := by
  intro z
  obtain ⟨w,m⟩ := slots z
  rcases m with rfl|rfl|rfl
  · exact iff_of_true (by_default _ (by simp [outer,Rails.dart,pair_iff])) rfl
  · exact iff_of_true (by_default _ (by simp [back,Rails.dart,pair_iff])) rfl
  exact central c L _

end
end Reach.Poll
