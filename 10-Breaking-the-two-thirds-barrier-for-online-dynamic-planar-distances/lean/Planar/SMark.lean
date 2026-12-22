module
public import Planar.SExcursion

@[expose] public section

namespace Planar.SCPU.Board
open Target QCircuit QCircuit.Layout QPiece Cell QFace
open scoped Classical

variable (b : Board) (j : b.p.F)

noncomputable def start := b.p.region.delegate j
theorem start_face : b.p.face (b.start j) = j := b.p.region.delegate_on j

theorem last : b.p.rim j = offset b.p.A.next (b.start j) (b.p.region.pre (b.start j))+1 :=
  b.p.last _ _ _ (b.start_face _) (b.p.region.inv.right _)

theorem backward : Along b.p.A.next (b.start j) (b.p.region.pre (b.start j)) :=
  (b.p.G.regions.iff _ _).mp (b.p.region.pre_same _).symm

theorem bounded {d : b.p.D} (h : b.p.face d = j) :
    offset b.p.A.next (b.start j) d < b.p.rim j := by
  rw [b.last]
  exact Nat.lt_succ_of_le (offset_last (b.backward _) (b.p.region.inv.right _)
    ((b.p.G.regions.iff _ _).mp ((b.start_face _).trans h.symm)))

theorem numbered {i} (h : i < b.p.rim j) :
    offset b.p.A.next (b.start j) (visit b.p.A.next (b.start j) i) = i := by
  rw [b.last] at h
  exact offset_fixed (b.backward _) (Nat.le_of_lt_succ h)

noncomputable def line : b.p.A.Listing b.p.face (b.p.rim j) where
  first := b.start j
  atD := visit b.p.A.next (b.start j)
  same i _ := (b.p.G.regions.iff _ _).mpr (follows ..)
  later t u l h := by rw [b.numbered j (Nat.lt_trans l h),b.numbered j h];exact l

def allowed (x : b.p.V) (d : b.p.D) :=
  b.p.A.vertex d = x ∧ (b.p.active x → b.p.region.port d)

theorem port_exists (x) : ∃ d, b.allowed x d := by
  by_cases h : b.p.active x
  · obtain ⟨d,e,v⟩ := h;exact ⟨d,e,fun _ => v⟩
  obtain ⟨d,e⟩ := b.p.G.stars.full x
  exact ⟨d,e,fun q => False.elim (h q)⟩

noncomputable def corner (x) := b.d.menu.find (b.allowed x) (b.port_exists x)
theorem corner_ok (x) : b.allowed x (b.corner x) := b.d.menu.ok _ _

noncomputable def atFace (x) := b.p.face (b.corner x)
noncomputable def pos (x) := offset b.p.A.next (b.start (b.atFace x)) (b.corner x)

theorem pos_lt (x) : b.pos x < b.p.rim (b.atFace x) := b.bounded _ rfl
theorem at_corner (x) : (b.line (b.atFace x)).atD (b.pos x) = b.corner x :=
  (offset_ok ((b.p.G.regions.iff _ _).mp (b.start_face (b.atFace x)))).1

noncomputable def path (k : b.p.F) :
    Compass b.p.G (b.p.face (b.line j).first) (b.p.face (b.line k).first) :=
  Compass.tree b.p.G (b.net.dual.breadth (fun _ => True) b.net.dual.everything
    (b.p.face (b.line j).first)) (b.p.face (b.line k).first)

noncomputable def atlas : Atlas b.p where
  v := b.v.key
  f := b.f.key
  inj := b.v.inj
  face := b.f.inj
  marks := b.v.menu.kept b.p.active
  unique := b.v.uniq.filter _
  active := by intro x;simp [Menu.kept,Dict.menu,b.v.full]
  holes := b.f.menu.kept b.p.region.hole
  distinct := b.f.uniq.filter _
  mem := by intro x;simp [Menu.kept,Dict.menu,b.f.full]
  line := b.line
  head := b.start_face
  atFace := b.atFace
  pos := b.pos
  place x h := ⟨List.mem_filter.mpr ⟨b.f.full _,decide_eq_true ((b.corner_ok x).2 h)⟩,
    b.pos_lt x,(congrArg b.p.A.vertex (b.at_corner x)).trans (b.corner_ok x).1⟩
  path := b.path

theorem rim_le : b.p.rim j ≤ b.p.h := b.p.G.darts.bound _

end Planar.SCPU.Board
