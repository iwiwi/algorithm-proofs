module
public import Reach.Logical

@[expose] public section

/-! A saved component exports an archive, its layout on the port
names, and the incident place assignment. -/
namespace Reach.Ports
open Flux Tape Thirds Naming Cost Model
open Classical
variable {n : Nat} {c d : Component n} {T : Places} {D : PredV Nat} {old bank : Cache}
    {g : c.Alloc} {h : d.Alloc} {v : c.Tree} {z : d.Tree}

namespace Component
abbrev logical (c : Component n) := graphOf c.f.p c.M
noncomputable abbrev trace (c : Component n) (v : c.Tree) := (c.shape v).archive
noncomputable abbrev dom (c : Component n) := tags (c.address fun _ => 0) ones
noncomputable abbrev numbered (c : Component n) (g : c.Alloc) :=
  numberedEdges c.support (c.address g)
noncomputable abbrev records (c : Component n) (g : c.Alloc) :=
  arrows c.support (c.address g) c.bits
noncomputable abbrev read (c : Component n) (g : c.Alloc) :=
  Thirds.source (c.numbered g) (enable c.bits)
abbrev Board (c : Component n) (g : c.Alloc) :=
  Panel (c.numbered g) (side c.dual) (rot c.order) (rails c.edges)
abbrev Stored (c : Component n) (g : c.Alloc) (R : c.Board g) :=
  Archive (c.records g) (4*(6*n)) (arena (6*n)) R

structure Saved (c : Component n) (v : c.Tree) (g : c.Alloc) : Type 1 where
  panel : c.Board g
  info : c.Stored g panel
  layout : info.layout = v.expand c.support (c.address g)
  named : c.places g
  tree : ∃ t, v.valid c.support t
  top : v.set = ones

def Accept (c : Component n) (g : c.Alloc) (old bank : Cache) (D : PredV Nat) :=
  Welcome c.support c.dual c.order c.edges c.bits (c.address g)
    ones (4*(6*n)) (arena (6*n)) old bank (centers D) (physical (centers D))

theorem shape_valid {t} (h : v.valid c.support t) (s : c.places g) :
    (c.shape v).Partition := by
  rw [← c.shape_eq _ g]
  exact v.split (c.location s).1 h

theorem Saved.library (l : c.Saved v g) :
    Consistent (c.trace v) ∧ domains (c.trace v) c.dom := by
  obtain ⟨_,e⟩ := l.tree
  have part := shape_valid e l.named
  have same : (c.shape v).area = c.dom := by rw [shape,VertexTree.display_area,l.top]
  exact ⟨part.consistent,same ▸ part.domains⟩

theorem Saved.welcome (l : c.Saved v g) (now : d.places h)
    (stable : respects c.f.ends d.f.ends c.a d.a g h) {turn}
    (edit : Edit c.f.ends d.f.ends c.f.rot d.f.rot (c.f.dir c.M) (d.f.dir d.M)
      c.a d.a D turn) : d.Accept h (c.trace v) l.info.bank D := by
  obtain ⟨_,e⟩ := l.tree
  have z := edit.welcome (d := c.f.side) (c := d.f.side) (A := d.edges)
    c.inject d.inject c.f.loopless d.f.loopless (d.f.simple d.simple)
    l.named now stable (c.f.connected c.sphere.connected c.labels c.root)
    l.info e l.layout ⟨_,d.plane.faces⟩
  rw [trace,← c.shape_eq _ g]
  exact z

end Component
end Reach.Ports
