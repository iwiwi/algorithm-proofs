module
public import Reach.FitDarts

@[expose] public section

/-! Each component is represented by a function of its own incidences. This ensures literal reuse outside the edit. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

abbrev Origin (X : Graph n) := { x // used X x }
def localPart (X : Graph n) (v : Origin X) := part X v.val
abbrev Island (X : Graph n) := Labels (localPart X)

def island {X : Graph n} (x : Fin n) (u : used X x) : Island X := label (localPart X) ⟨x,u⟩

theorem island_at (i : Island X) : ∃ x, used X x ∧ i.val = part X x := by
  obtain ⟨x,e⟩ := i.seen
  exact ⟨_,x.property,e.symm⟩

theorem island_live (i : Island X) (e) (h : active i.val e) : live X e := by
  obtain ⟨x,_,t⟩ := island_at i
  rw [t] at h
  exact h.2.2

theorem island_eq {i j : Island X} {x} (u : endAt i.val x) (v : endAt j.val x) : i = j := by
  obtain ⟨y,_,p⟩ := island_at i
  obtain ⟨z,_,q⟩ := island_at j
  rw [p] at u
  rw [q] at v
  exact label_inj ((p.trans (part_member u)).trans (q.trans (part_member v)).symm)

theorem chosen_eq {Z : Type 1} {P Q : Z → Prop} (h : ∃ x, P x) (k : ∃ x, Q x)
    (e : ∀ z, P z ↔ Q z) : Classical.choose h = Classical.choose k := by
  have m : P = Q := funext (fun z => propext (e z))
  subst Q; rfl

namespace Layout
variable (a : Layout X)

theorem pack (i : Island X) :
    ∃ g : Pairs.Map n, Fitted i.val X a.r a.a g.asGroup := by
  obtain ⟨x,h,t⟩ := island_at i
  obtain ⟨d,w⟩ := a.top x h
  rw [t]
  exact fitted_map d w (fun _ k => k.2.2) a.slots

noncomputable def select (i : Island X) := Classical.choose (a.pack i)
noncomputable def block (i : Island X) := (a.select i).asGroup

theorem fitted (i : Island X) : Fitted i.val X a.r a.a (a.block i) :=
  Classical.choose_spec (a.pack i)

theorem stable (b : Layout Y) {i : Island X} {j : Island Y}
    (eq : i.val = j.val)
    (bit : ∀ e, active i.val e → (active X e ↔ active Y e))
    (rot : ∀ e, active i.val e → a.r e = b.r e)
    (slot : ∀ e, active i.val e → a.a e = b.a e) :
    a.block i = b.block j := by
  apply congrArg Pairs.Map.asGroup
  apply chosen_eq (a.pack i) (b.pack j)
  intro g
  rw [←eq]
  exact ⟨fun f => f.adjust bit rot slot,
    fun f => f.adjust (fun _ m => (bit _ m).symm)
      (fun _ m => (rot _ m).symm) (fun _ m => (slot _ m).symm)⟩

theorem separate_blocks {i j : Island X} {v : Nat}
    (m : (a.block i).c.dom v = true) (q : (a.block j).c.dom v = true) : i = j := by
  obtain ⟨z,h,_⟩ := tag_on.mp m
  obtain ⟨w,k,_⟩ := tag_on.mp q
  change 4*(a.block i).c.a z = v at h
  change 4*(a.block j).c.a w = v at k
  rw [(a.fitted i).name] at h
  rw [(a.fitted j).name] at k
  have l := (a.fitted i).edge z
  have r := (a.fitted j).edge w
  have e := a.slots.2 _ (island_live i _ l) _ (island_live j _ r) (by omega)
  rw [←e] at r
  exact island_eq (x:=(key _ z).1) ⟨_,l⟩ ⟨_,r⟩

theorem clean_list {l : List (Island X)} (u : l.Nodup) : Pairs.clean (l.map a.block) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨k,q⟩ := List.nodup_cons.mp u
    refine ⟨?_,ih q⟩
    intro v m t
    suffices ∃ j, j ∈ l ∧ (a.block j).c.dom v = true by
      obtain ⟨j,p,r⟩ := this
      exact k ((a.separate_blocks m r).symm ▸ p)
    clear ih k q m u
    induction l with
    | nil => contradiction
    | cons j l ih =>
      rcases Bool.or_eq_true_iff.mp t with h|h
      · exact ⟨_,.head _,h⟩
      obtain ⟨z,p,q⟩ := ih h
      exact ⟨_,.tail _ p,q⟩

end Layout

end Reach.Rotation
