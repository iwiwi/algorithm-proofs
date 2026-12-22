module
public import Reach.WorldAtlas

@[expose] public section

/-! Match surviving ports by their two original vertices. New edge types and new local labels are permitted. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}
variable {r s : Key n → Key n} {c d : Key n → Nat} {g h : Block n}

def synced (g h : Block n) (u : g.c.ports → h.c.ports) :=
  ∀ x, key h (u x) = key g x

theorem link_ports (l : Fitted G X r c g) (t : Fitted H Y s d h)
    (sub : ∀ e, active G e → active H e) :
    ∃ u, synced g h u := by
  refine Classical.axiomOfChoice (β:=fun _ : g.c.ports => h.c.ports)
    (r:=fun x y => key h y = key g x) ?_
  intro z
  exact (t.darts _).mpr (sub _ (l.edge z))

theorem matched_edge (l : Fitted G X r c g) {z w : g.c.ports}
    (e : key g w = key g z ∨ key g w = (key g z).swap) : w.1 = z.1 := by
  rcases e with q|q
  · rw [l.unique q]
  rw [←key_twin] at q
  rw [l.unique q]; rfl

theorem port_mate (t : Fitted H Y s d h) {u : g.c.ports → h.c.ports} (m : synced g h u)
    (z) : u (twin z) = twin (u z) :=
  t.unique ((m _).trans ((key_twin _ _).trans (by rw [key_twin,m _])))

theorem port_name (l : Fitted G X r c g) (t : Fitted H Y s d h)
    {u : g.c.ports → h.c.ports} (m : synced g h u) (z)
    (e : c (key g z) = d (key g z)) : g.c.a z = h.c.a (u z) := by
  rw [l.name,t.name,m _,e]

theorem port_flag (l : Fitted G X r c g) (t : Fitted H Y s d h)
    {u : g.c.ports → h.c.ports} (m : synced g h u) (z)
    (e : active X (key g z) ↔ active Y (key g z)) : g.c.M z = h.c.M (u z) := by
  apply Bool.eq_iff_iff.mpr
  rw [l.flag,t.flag,m _,e]

theorem port_turn (l : Fitted G X r c g) (t : Fitted H Y s d h)
    {u : g.c.ports → h.c.ports} (m : synced g h u) (z)
    (e : r (key g z) = s (key g z)) : h.c.f.r (u z) = u (g.c.f.r z) := by
  apply t.unique
  rw [t.turn,m _,m _,l.turn,e]

theorem port_onto (l : Fitted G X r c g) (t : Fitted G Y s d h)
    {u : g.c.ports → h.c.ports} (m : synced g h u) (z) : ∃ y, u y = z := by
  obtain ⟨y,q⟩ := (l.darts _).mpr (t.edge z)
  exact ⟨_,t.unique ((m y).trans q)⟩

theorem port_toggle (l : Fitted G X r c g) (t : Fitted G Y s d h)
    (z : Replace a.atlas.groups b.atlas.groups g h) {e}
    (edge : active G e)
    (flag : ∀ f, active G f → f ≠ e → f ≠ e.swap → (active X f ↔ active Y f))
    (name : ∀ f, active G f → c f = d f)
    (same : ∀ f, active G f → r f = s f) :
    PlaneSteps a.atlas b.atlas 3 := by
  obtain ⟨u,m⟩ := link_ports l t (fun _ v => v)
  obtain ⟨v,rfl⟩ := (l.darts _).mpr edge
  refine .toggle z u v.1 (fun w => port_name l t m w (name _ (l.edge w)))
    (port_onto l t m) (port_mate t m) ?_ (fun w => port_turn l t m w (same _ (l.edge w)))
  intro w i
  exact port_flag l t m w (flag _ (l.edge w)
    (fun f => i (matched_edge l (.inl f))) (fun f => i (matched_edge l (.inr f))))

theorem port_insert (l : Fitted G X r c g) (t : Fitted H Y s d h)
    (sub : ∀ e, active G e → active H e)
    (z : h.c.ports)
    (flag : ∀ f, active G f → (active X f ↔ active Y f))
    (name : ∀ f, active G f → c f = d f)
    (turn : ∀ f, active G f → r f = s f ∨ s f = key h z ∨ s f = (key h z).swap) :
    ∃ u, OneArc g.c.f h.c.f g.c.M h.c.M g.c.a h.c.a u z.1 := by
  obtain ⟨u,m⟩ := link_ports l t sub
  refine ⟨u,fun w => port_name l t m w (name _ (l.edge w)),port_mate t m,
    fun w => port_flag l t m w (flag _ (l.edge w)),?_⟩
  intro w
  rcases turn _ (l.edge w) with q|q
  · exact .inl (port_turn l t m _ q)
  right
  apply matched_edge t
  rw [t.turn,m _]
  exact q

end Reach.Rotation
