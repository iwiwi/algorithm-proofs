module
public import Reach.Spokes

@[expose] public section

/-! The auxiliary fan may have arbitrarily many outgoing arcs, but any
alternation witness uses just two of them. -/
namespace Reach.Words
open Flux Gap Extract

variable {V E : Type} {p : Ends V E} {L A B : List E} {W : List (List E)}
    {G : Rel V} {S : PredV V} {X Y : PredV (Option V)} {x y z : V}
    {pos : Nat → V} {n : Nat}

def guarded (G : Rel V) (S : PredV V) (X : PredV (Option V)) :=
  fun a b => hub G S a b ∧ X a ∧ X b

theorem avoids (P : PredV V) {t : Option V} (r : Path (guarded G S X) (some x) t) :
    ∃ y, t = some y ∧ Path (guarded G P X) (some x) (some y) := by
  induction r with
  | nil => exact ⟨x,rfl,.nil⟩
  | @step a b _ e ih =>
    obtain ⟨z,rfl,p⟩ := ih
    cases b with
    | none => exact False.elim e.1
    | some u => exact ⟨u,rfl,p.step e⟩

theorem one_spoke {t : Option V} (r : Path (guarded G S X) none t) :
    t = none ∨ (∃ x, S x ∧ ∀ P : PredV V, P x → Path (guarded G P X) none t) := by
  induction r with
  | nil => exact .inl rfl
  | @step a b _ e ih =>
    cases b with
    | none => exact .inl rfl
    | some v =>
      right
      cases a with
      | none =>
        exact ⟨v,e.1,fun _ k => .edge ⟨k,e.2⟩⟩
      | some u =>
        obtain ⟨x,m,h⟩ := ih.resolve_left (by simp)
        exact ⟨x,m,fun P k => (h P k).step e⟩

def choose (a b : V) : PredV V := fun z => z = a ∨ z = b

theorem localize (s : ∃ v, S v) (m : Star (hub G S) X (some x) (some y)) :
    ∃ a b, S a ∧ S b ∧ Star (hub G (choose a b)) X (some x) (some y) ∧
      (X none ∨ ∀ P, Star (hub G P) X (some x) (some y)) := by
  obtain ⟨root,u,v,h⟩ := m
  cases root with
  | none =>
    obtain ⟨a,k,i⟩ := (one_spoke u).resolve_left (by simp)
    obtain ⟨b,r,j⟩ := (one_spoke v).resolve_left (by simp)
    exact ⟨a,b,k,r,⟨none,i _ (.inl rfl),j _ (.inr rfl),h⟩,.inl h⟩
  | some q =>
    obtain ⟨a,k⟩ := s
    have all (P) : Star (hub G P) X (some x) (some y) := by
      obtain ⟨u,e,w⟩ := avoids P u
      obtain ⟨v,f,r⟩ := avoids P v
      cases e; cases f
      exact ⟨_,w,r,h⟩
    exact ⟨a,a,k,k,all _,.inr all⟩

theorem two_spokes (s : ∃ v, S v) {u v : V}
    (one : Star (hub G S) X (some x) (some y))
    (two : Star (hub G S) Y (some u) (some v))
    (pr : ∀ a b, S a → S b →
       Star (hub G (choose a b)) X (some x) (some y) →
       Star (hub G (choose a b)) Y (some u) (some v) → ∃ z, X z ∧ Y z) :
    ∃ z, X z ∧ Y z := by
  obtain ⟨a,b,ea,eb,r,ha⟩ := localize s one
  obtain ⟨i,j,ei,ej,q,hb⟩ := localize s two
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · exact ⟨none,ha,hb⟩
    · exact pr a b ea eb r (hb _)
  · exact pr i j ei ej (ha _) q

theorem enlarged (h : InGraph G p L) (a b : V) :
    InGraph (hub G (choose a b)) (center p a b) (more L) := by
  rintro (_|x) (_|y) e
  · contradiction
  · rcases e with rfl|rfl
    · exact ⟨.inr false,List.mem_append.mpr (.inr (by simp)),.inl rfl⟩
    · exact ⟨.inr true,List.mem_append.mpr (.inr (by simp)),.inl rfl⟩
  · contradiction
  · obtain ⟨i,m,w⟩ := h _ _ e
    exact ⟨.inl i,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,m,rfl⟩)),old_join w⟩

theorem hub_facial [DecidableEq E] {q : List V}
    (g : Map p L (A::B::W)) (nd : L.Nodup)
    (arcs : InGraph G p L) (inside : Trip p x x A q)
    (outside : Trip p y y B (stops pos n))
    (start : ∃ u, S u) (sites : ∀ u, S u → u ∈ q) :
    Facial (hub G S) (fun i => some (pos i)) n := by
  intro i j k l ord u v X Y one two
  apply two_spokes start one two
  intro a b m r
  obtain ⟨w,z,perm,h,k⟩ := chord inside (sites _ m) (sites _ r)
  have graph := insert_spokes g perm h k
  have out : Trip (center p a b) (some y) (some y) (old B) (stops (fun i => some (pos i)) n) := by
    unfold stops
    rw [show (List.range n).map (fun i => some (pos i)) =
         ((List.range n).map pos).map some from List.map_map.symm]
    exact outside.rename _ _ _ (fun _ _ _ => old_join)
  have hit : old B ∈ splitFaces w z (B :: W) := .tail _ (.tail _ List.mem_cons_self)
  exact face graph (more_unique nd) (enlarged arcs a b) hit (rim out) _ _ _ _ ord u v X Y

end Reach.Words
