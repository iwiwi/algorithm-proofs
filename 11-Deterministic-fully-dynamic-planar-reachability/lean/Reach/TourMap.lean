module
public import Reach.TourSplit

@[expose] public section

/-! The recovered vertex permutation is the successor of the tree mate. Pair the remaining returns and certify the full sphere map. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
namespace Pin
variable {k : Rank} (t : Tour A E r k) {i j d l : Pin A E r}
  {π : Pin A E r → Pin A E r} (h : Inject π) (q : Chords.Linear π (num k))

noncomputable def canvas (t : Tour A E r k) {π : Pin A E r → Pin A E r} (h : Inject π)
    (q : Chords.Linear π (num k)) : Canvas A E r where
  X := Pin A E r
  s := ⟨(splitRig t h).face,mate t,(splitRig t h).face_inj,inv t⟩
  p := fromV
  spot _ _ := vertex t h q
  edge i := i.property
  dart {x y} p := ⟨⟨(x,y),p⟩,rfl,rfl⟩
  simple _ _ := unique

include t h q

theorem cut_pair (i : Pin A E r) : (canvas t h q).cut.t i = pull t i := by
  by_cases p : i.active
  · exact ((canvas t h q).cut_on p).trans (on t p).symm
  exact ((canvas t h q).cut_off p).trans (off t p).symm

theorem cut_face : (canvas t h q).cut.face = π := by
  funext x
  change π (pull t ((canvas t h q).cut.t x)) = π x
  exact congrArg π ((congrArg (pull t) (cut_pair t h q x)).trans (twin t x))

theorem entry (u : localG A E r x y) : (canvas t h q).label (num k) x y = k x y :=
  (canvas t h q).at_label (num k) (⟨(x,y),u⟩ : Pin A E r)

theorem finish_map (p : Clears A E r k) : (canvas t h q).s.planar := by
  have o : Chords.Linear (canvas t h q).cut.face (num k) := by rw [cut_face]; exact q
  apply (Canvas.flat_at o t.g t.root).mpr
  intro e f a b n
  unfold DF.apart tip plug
  rw [entry t h q (t.edge a),entry t h q (t.inv a),entry t h q (t.edge b),entry t h q (t.inv b)]
  exact p a b n

theorem from_keys (p : allowed (plain E)) (d : Ranked t.g r k)
    (m : Placed A E r k t.g.layout.signs) : (canvas t h q).s.planar :=
  finish_map t h q (t.clear p d m)

end Pin

end Reach.DF
