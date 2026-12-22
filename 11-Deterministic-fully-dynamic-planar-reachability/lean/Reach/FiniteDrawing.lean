module
public import Reach.DepthSolve
public import Reach.CyclicGate
public import Reach.WagnerSphere

@[expose] public section

/-! An unbounded identifier type is harmless for the planarity argument. Restrict to the finite active set and carry the result back by the inclusion. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

theorem minor_map {G : Rel X} {H : Rel V} (f : X → V) (i : Inject f)
    (k : ∀ x y, G x y → H (f x) (f y)) : minor G H := by
  refine ⟨fun x y => y=f x,fun _ => Wagner.singleton ..,?_,?_⟩
  · exact fun _ _ _ h l => i (h.symm.trans l)
  exact fun a b e => ⟨_,_,rfl,rfl,k a b e⟩

theorem drawing_map {G : Rel X} {H : Rel V} (d : Drawing G) (f : X → V) (i : Inject f)
    (k : ∀ x y, H x y ↔ ∃ a b, f a = x ∧ f b = y ∧ G a b) : Nonempty (Drawing H) := by
  refine ⟨⟨d.X,d.dart,d.s,f ∘ d.p,?_,?_,fun x t => d.different x (i t),
    fun _ _ h l => d.simple _ _ (i h) (i l),d.connected,d.flat⟩⟩
  · intro x y
    exact (d.spot _ _).trans ⟨congrArg f,fun e => i e⟩
  intro x y; rw [k]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    obtain ⟨z,t,rfl,rfl⟩ := (d.joins ..).mp h
    exact ⟨z,t,rfl,rfl⟩
  rintro ⟨z,_,rfl,rfl⟩
  exact ⟨_,_,rfl,rfl,d.edge _⟩

theorem finite_support {P : PredV X} {L : List X} (h : ∀ x, P x → x ∈ L) : Listed (Subtype P) := by
  classical
  refine of_cover ((L.filter (fun x => decide (P x))).attach.map
    (fun a => (⟨a.val,by simpa using (List.mem_filter.mp a.property).2⟩ : Subtype P))) ?_
  intro x
  have p : x.val ∈ L.filter (fun t => decide (P t)) := List.mem_filter.mpr ⟨h _ x.property,decide_eq_true x.property⟩
  exact List.mem_map.mpr ⟨⟨_,p⟩,List.mem_attach ..,rfl⟩

theorem finite_drawing {G : Rel X} [Listed (Subtype (endAt G))]
    (b : both G) (k : clean G) (m : allowed G) (t : linked G) (l : ∃ x, endAt G x) :
    Nonempty (Drawing G) := by
  let H : Rel (Subtype (endAt G)) := fun x y => G x.val y.val
  have u : Inject (@Subtype.val X (endAt G)) := fun {_ _} h => Subtype.ext h
  have h : allowed H := m.minor_closed (minor_map _ u (fun _ _ => id))
  have p : linked H := fun a c _ _ => (keep_path (G:=G) (H:=H)
    (fun _ _ e _ => b.at_right e) (fun _ _ => Iff.rfl) a c).mpr (t _ _ a.property c.property)
  obtain ⟨x,y,w⟩ := l
  have r : ∃ x, endAt H x := ⟨⟨x,y,w⟩,⟨y,b.at_right w⟩,w⟩
  obtain ⟨d⟩ := connected_drawing _ H (fun {_ _} e => b e) (fun _ e => k _ e) h p r
  apply drawing_map d _ u
  intro x y
  exact ⟨fun e => ⟨⟨x,y,e⟩,⟨y,b.at_right e⟩,rfl,rfl,e⟩,by rintro ⟨_,_,rfl,rfl,e⟩; exact e⟩

end Reach.DF
