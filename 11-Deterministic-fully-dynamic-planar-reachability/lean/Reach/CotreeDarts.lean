module
public import Reach.DartCuts

@[expose] public section

/-! Count directed tree arcs and their mates on the sphere. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

structure Span (G T : Rel V) (r : V) (d : V → Nat) : Prop where
  tree : Arbo.Tree T r (endAt G) d
  sub : ∀ ⦃a b⦄, T a b → G a b

variable (c : Drawing G)

def descending (c : Drawing G) (T : Rel V) := fun x => T (c.p x) (c.p (c.s.t x))
def onTree (c : Drawing G) (T : Rel V) := fun x => descending c T x ∨ descending c T (c.s.t x)

theorem descending_count [Listed V] (s : Span G T r d) :
    size (descending c T) + 1 = cycles c.s.r := by
  have hc : cycles c.s.r = size (endAt G) := by
    have e : endAt G = ran c.p := funext fun v => propext (c.at_iff v)
    rw [e]; exact parts_eq fun x y => (orb_eq c.s.perm).trans (c.spot x y)
  rw [hc]
  have no (a b) (t : T a b) : b ≠ r := by
    intro e
    have m := s.tree.strict _ _ t
    rw [e,s.tree.zero] at m
    omega
  have l : size (fun v => endAt G v ∧ v ≠ r) = size (descending c T) := by
    obtain ⟨k,h⟩ := listing (descending c T)
    apply size_inject h (fun x => c.p (c.s.t x))
    · intro a x b y u
      have v : T (c.p b) (c.p (c.s.t a)) := u.symm ▸ (show T (c.p b) (c.p (c.s.t b)) from y)
      exact c.simple _ _ (s.tree.unique _ _ _ x v) u
    intro v
    constructor
    · rintro ⟨w,z⟩
      obtain ⟨u,e,_⟩ := (s.tree.last w).resolve_left z
      obtain ⟨x,_,rfl,rfl⟩ := (c.joins u v).mp (s.sub e)
      exact ⟨x,e,rfl⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨(s.tree.present _ _ h).2, no _ _ h⟩
  rw [←l,←size_add (a:=r) (by simp)]
  apply size_ext
  intro v
  by_cases q : v=r
  · subst v; simp [s.tree.root]
  simp [q]

theorem mate_count (P : PredV c.X) :
    size (fun x => P (c.s.t x)) = size P := by
  obtain ⟨k,w⟩ := listing P
  apply size_inject w c.s.t (fun _ _ _ _ => c.s.mate)
  intro y
  exact ⟨fun h => ⟨_,h,c.s.inv _⟩,fun ⟨x,h,e⟩ => by rw [←e,c.s.inv]; exact h⟩

theorem onTree_count [Listed V] (s : Span G T r d) :
    size (onTree c T) + 2 = 2 * cycles c.s.r := by
  have q : ∀ x, descending c T x → descending c T (c.s.t x) → False := by
    intro x u v
    unfold descending at *
    rw [c.s.inv] at v
    exact Nat.lt_asymm (s.tree.strict _ _ u) (s.tree.strict _ _ v)
  have k := descending_count c s
  unfold onTree
  rw [size_union q,mate_count]
  omega

theorem onTree_pair (x) : onTree c T (c.s.t x) ↔ onTree c T x := by
  simp only [onTree,c.s.inv,or_comm]

end Reach.Paths
