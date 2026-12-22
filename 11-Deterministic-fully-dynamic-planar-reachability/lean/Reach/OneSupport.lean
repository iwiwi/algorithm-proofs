module
public import Reach.SteadyLayout

@[expose] public section

/-! Adding one undirected edge touches the stars of its endpoints and merges at most two old components. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

structure Gains (X Y : Graph n) (x y : Fin n) : Prop where
  fresh : ¬ ground X x y
  added : ground Y x y
  more : ∀ e, live X e → live Y e
  just : ∀ e, live Y e → live X e ∨ e = (x,y) ∨ e = (y,x)
  flag : ∀ e, live X e → (active X e ↔ active Y e)

structure Gain (a : Layout X) (b : Layout Y) (x y : Fin n) : Prop extends Gains X Y x y where
  slot : ∀ e, live X e → a.a e = b.a e
  turn : ∀ e, live X e → a.r e = b.r e ∨ b.r e = (x,y) ∨ b.r e = (y,x)

def near (X : Graph n) (x y z : Fin n) := Path (ground X) z x ∨ Path (ground X) z y

theorem dist_next {w : Fin n} (h : ¬near X x y z) (t : Path (ground X) z w) :
    ¬near X x y w := fun m => h (m.imp t.trans t.trans)

namespace Gains
variable (t : Gains X Y x y)
include t

theorem rise {u v} (m : Path (ground X) u v) : Path (ground Y) u v :=
  m.expand fun i j e => .edge (t.more (i,j) e)

theorem close (m : near X x y z) : Path (ground Y) x z := by
  rcases m with w|w
  · exact (ground_both Y).rev (t.rise w)
  exact (Path.edge t.added).trans ((ground_both Y).rev (t.rise w))

theorem far_edge {u v} (h : ¬near X x y u) (m : ground Y u v) : ground X u v := by
  rcases t.just (u,v) m with q|q|q
  · exact q
  · obtain rfl := congrArg Prod.fst q
    exact (h (.inl .nil)).elim
  obtain rfl := congrArg Prod.fst q
  exact (h (.inr .nil)).elim

theorem far_path {u} (h : ¬near X x y z) (p : Path (ground Y) z u) :
    Path (ground X) z u := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact ih.step (t.far_edge (dist_next h ih) e)

theorem far_eq (h : ¬near X x y z) : part X z = part Y z := by
  funext u v
  apply propext
  exact ⟨fun m => ⟨t.rise m.1,t.rise m.2.1,t.more (u,v) m.2.2⟩,
    fun m => ⟨t.far_path h m.1,t.far_path h m.2.1,
      t.far_edge (dist_next h (t.far_path h m.1)) m.2.2⟩⟩

theorem up {z} (m : used X z) : used Y z := by
  obtain ⟨v,e⟩ := m
  exact ⟨v,t.more (z,v) e⟩

theorem down {z} (h : ¬near X x y z) (m : used Y z) : used X z := by
  obtain ⟨v,e⟩ := m
  exact ⟨v,t.far_edge h e⟩

theorem enlarged (h : near X x y z) (e) (m : active (part X z) e) :
    active (part Y x) e :=
  ⟨(t.close h).trans (t.rise m.1),(t.close h).trans (t.rise m.2.1),t.more e m.2.2⟩

end Gains

namespace Gain
variable (t : Gain a b x y)
include t

theorem off_turn {e} (m : live X e) (h : ¬near X x y e.1) : a.r e = b.r e := by
  have u := (b.top.next (t.more _ m)).2.symm
  rcases t.turn _ m with w|w|w
  · exact w
  · have r : e.1 = x := u.trans (congrArg Prod.fst w)
    exact (h (.inl (r.symm ▸ (show Path (ground X) x x from .nil)))).elim
  have r : e.1 = y := u.trans (congrArg Prod.fst w)
  exact (h (.inr (r.symm ▸ (show Path (ground X) y y from .nil)))).elim

theorem far_same (h : ¬near X x y z) (u : used X z) (v : used Y z) :
    a.owner z u = b.owner z v :=
  a.keep_owner b (t.toGains.far_eq h) (fun _ m => t.flag _ m.2.2)
    (fun _ m => t.off_turn m.2.2 (dist_next h m.1)) (fun _ m => t.slot _ m.2.2)

theorem leaves {g : Block n} (m : g ∈ a.atlas.groups) (q : g ∉ b.atlas.groups) :
    ∃ z, ∃ u : used X z, g = a.owner z u ∧ near X x y z := by
  obtain ⟨z,u,rfl⟩ := a.owners m
  refine ⟨z,u,rfl,Classical.byContradiction fun h => q ?_⟩
  rw [t.far_same h u (t.toGains.up u)]
  exact b.owner_in _

theorem arrives {g : Block n} (m : g ∈ b.atlas.groups) (q : g ∉ a.atlas.groups)
    (v : used Y x) : g = b.owner x v := by
  obtain ⟨z,u,rfl⟩ := b.owners m
  by_cases h : near X x y z
  · exact (b.owner_eq (u:=v) (v:=u) (t.toGains.close h)).symm
  exact (q (by rw [←t.far_same h (t.toGains.down h u) u]; exact a.owner_in _)).elim

end Gain

end Reach.Rotation
