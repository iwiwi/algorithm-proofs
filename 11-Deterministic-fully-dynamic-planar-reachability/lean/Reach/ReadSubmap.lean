module
public import Reach.PlanarSubmap

@[expose] public section

/-! A certified subdrawing inherits the cyclic subsequence at
every vertex. This lemma also describes its first-return search. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G H : Rel V} {p : X → V} {s : Rig X}

theorem strip_walk [Listed X] (s : Rig X)
    (hit : ∀ x, ∃ y : s.Active, Orbit s.r x y.val) :
    ∃ z : Rig s.Active, z.t = s.across ∧
      (∃ f, Compression s.r Subtype.val z.r f) ∧
      (∀ x, z.t x ≠ x) ∧ z.mass = s.mass ∧ z.score = s.score := by
  obtain ⟨r,l,c⟩ := compress s.r s.perm _ all (Subtype.val : s.Active → X)
    (fun {_ _} e => Subtype.ext e)
  let z : Rig s.Active := ⟨r,s.across,induced_inj s.perm c,s.across_back⟩
  obtain ⟨_,cf⟩ := s.face_pass c
  have no (x : s.Active) : z.t x ≠ x := fun e => x.property (congrArg Subtype.val e)
  refine ⟨z,rfl,⟨l,c⟩,no,?_,?_⟩
  · rw [Rig.mass,size_ext (B:=fun _ => True) (fun x => iff_true_intro (no x)),size_all]
    exact pop_sub _
  · have star : cycles z.r = cycles s.r := retained s.perm c hit
    have rim : cycles z.face = cycles s.face := retained s.face_inj cf (s.live_face hit)
    rw [Rig.score,Rig.score,star,rim]

def inherited (d : Drawing G) (v : Drawing H) :=
  ∃ j : v.X → d.X, (∀ x, v.p x = d.p (j x)) ∧
    (∀ x, j (v.s.t x) = d.s.t (j x)) ∧
    (∀ x, ran j x ↔ H (d.p x) (d.p (d.s.t x))) ∧
    ∃ l, Compression d.s.r j v.s.r l

theorem send_line {Y : Type} {f : X → X} {g : Y → Y} (j : X → Y)
    (m : ∀ x, j (f x) = g (j x)) {x y l} (p : Line f x y l) :
    Line g (j x) (j y) (l.map j) := by
  induction p with
  | stop => exact .stop _
  | go _ ih => rw [List.map_cons]; apply Line.go; rw [←m]; exact ih

theorem send_compression {A Y : Type} {f : X → X} {g : Y → Y} {u : A → X}
    {r : A → A} {l} (j : X → Y) (i : Inject j) (m : ∀ x, j (f x) = g (j x))
    (c : Compression f u r l) : Compression g (j ∘ u) r (fun a => (l a).map j) := by
  refine ⟨comp_inj i c.inject,?_⟩
  intro a
  obtain ⟨w,t,h⟩ := c.leg a
  refine ⟨w.map j,by rw [t]; rfl,?_,⟨_,rfl⟩,?_⟩
  · rw [Function.comp_apply,←m]
    exact send_line j m h.walk
  intro y v q
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp v
  obtain ⟨b,e⟩ := q
  exact h.openRun x u ⟨b,i e⟩

theorem subdrawing (d : Drawing G) (b : both H) (sub : ∀ x y, H x y → G x y)
    (c : linked H) (live : ∃ x, endAt H x) : ∃ v : Drawing H, inherited d v := by
  obtain ⟨x,y,e⟩ := live
  obtain ⟨a,_,_⟩ := d.section_ink b sub e
  obtain ⟨z,t,⟨l,f⟩,no,m,r⟩ := strip_walk (d.sectionRig b) (d.section_hit b sub)
  let j := fun x : (d.sectionRig b).Active => x.val.val
  let p := d.p ∘ j
  have u : locates z p := fun _ _ => (travel f _ _).trans (d.section_spot b _ _)
  have mate (w) : j (z.t w) = d.s.t (j w) := by
    rw [t]; exact d.section_mate b w
  have k (v w) : H v w ↔ ink z p v w := by
    constructor
    · intro edge
      obtain ⟨i,h,s⟩ := d.section_ink b sub edge
      exact ⟨i,no _,h,by unfold p; rw [Function.comp_apply,mate]; exact s⟩
    rintro ⟨i,_,rfl,rfl⟩
    unfold p
    rw [Function.comp_apply,Function.comp_apply,mate]
    exact (d.section_live b i.val).mp i.property
  have connected := linked_solid u (fun _ _ => (k _ _).mp)
    (fun i => i.val.property) c
  have fit : z.flat := by
    rw [Rig.flat,m,r]
    exact (d.sectionRig b).planar_flat (d.section_planar b) a.val
  have diff (w) : p w ≠ p (z.t w) := by
    unfold p; rw [Function.comp_apply,Function.comp_apply,mate]; exact d.different _
  have one : exactDarts z p := by
    intro v w q u
    simp only [p,Function.comp_apply,mate] at u
    exact Subtype.ext (Subtype.ext (d.simple _ _ q u))
  let v : Drawing H := ⟨_,⟨a⟩,z,p,u,k,diff,one,connected,fit⟩
  refine ⟨v,j,fun _ => rfl,mate,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨w,rfl⟩
      exact (d.section_live b _).mp w.property
    intro w
    exact ⟨⟨⟨x,_,w⟩,(d.section_live b _).mpr w⟩,rfl⟩
  exact ⟨_,send_compression (g:=d.s.r) Subtype.val (fun {_ _} e => Subtype.ext e)
    (fun _ => rfl) f⟩

end Reach.Wagner
