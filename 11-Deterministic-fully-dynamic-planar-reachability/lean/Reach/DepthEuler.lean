module
public import Reach.DepthChords

@[expose] public section

/-! Planarity is exactly the numerical return test in any opening of the tree face. The forward direction uses the minor-based drawing theorem only for existence. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

namespace Canvas
variable {m : Canvas A E r} {w : m.X → Nat}

theorem flat_at (o : Chords.Linear m.cut.face w) (g : View A E) (h : Root A r) :
    m.s.planar ↔ Clears A E r (m.label w) := by
  constructor
  · intro p e f u v n
    obtain ⟨i,a⟩ := m.rep_exists g h u
    obtain ⟨j,b⟩ := m.rep_exists g h v
    have t := m.extension.necessary p (fun _ => m.connected g _ _)
    have d : j≠i := fun eq => n (a.unique (eq ▸ b))
    have l : j≠m.s.t i := fun eq => a.cannot (eq ▸ b)
    have z := t.free (a.fresh g) (b.fresh g) d l
    exact (pair_eq a b).mpr ((Chords.cut_iff m.cut.face_inj o (Ne.symm (m.live _))).mp z)
  intro q
  apply Chords.planar m.extension _ (m.division g).planar
  refine ⟨fun _ => m.tour g _ _,?_⟩
  intro i j u v n d
  obtain ⟨e,ue,a⟩ := fresh_back g u
  obtain ⟨f,vf,b⟩ := fresh_back g v
  have z : e≠f := by
    rintro rfl; exact (Carries.same a b).elim n d
  exact (Chords.cut_iff m.cut.face_inj o (Ne.symm (m.live _))).mpr
    (pair_on a b (q ue vf z))

theorem Opened.flat_iff (o : m.Opened w) (g : View A E) (h : Root A r) :
    m.s.planar ↔ Clears A E r (m.label w) := flat_at o.rank g h

end Canvas

namespace View
variable (g : View A E)
include g

theorem feasible_map (h : allowed (plain E)) (r : Nat)
    (t : ∃ x, endAt (localG A E r) x) : Nonempty (Drawing (localG A E r)) := by
  letI : Listed (Subtype (endAt (localG A E r))) :=
    finite_support (L:=E.map Prod.fst) (by
      rintro x ⟨y,k⟩
      exact List.mem_map.mpr ⟨(x,y),k.2.2.1,rfl⟩)
  exact finite_drawing (g.symmetric.on _) (local_clean A E r) (h.sub (fun _ _ z => z.2.2))
    (g.joined _) t

theorem open_feasible (p : allowed (plain E)) (h : Root A r)
    (t : ∃ x, endAt (localG A E r) x) : ∃ k, Contour A E r k ∧ Clears A E r k := by
  obtain ⟨d⟩ := g.feasible_map p r t
  let m := recordedCanvas d
  obtain ⟨z⟩ := d.dart
  obtain ⟨w,o⟩ := m.open_at g h z
  exact ⟨_,o.contour g h,(o.flat_iff g h).mp d.planar⟩

end View

end Reach.DF
