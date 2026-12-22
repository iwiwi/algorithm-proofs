module
public import Reach.RootRun

@[expose] public section

/-! Relabelling a graph by natural numbers can introduce isolated labels. Pull a forbidden minor back along an injection on the incident labels. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

variable {Y : Type} {F : Rel X} {G : Rel Y} {P : PredV Y}

def support (G : Rel Y) (P : PredV Y) : Rel (Subtype P) := fun a b => G a.val b.val

theorem reduce_minor (m : minor F G) (k : ∀ i, ∃ j, F i j)
    (v : ∀ a b, G a b → P a ∧ P b) : minor F (support G P) := by
  obtain ⟨B,c,d,h⟩ := m
  let M (i : X) (x : Subtype P) := B i x.val
  refine ⟨M,?_,fun i j x => d i j x.val,?_⟩
  · intro i
    obtain ⟨j,e⟩ := k i
    obtain ⟨u,w,b,_,f⟩ := h i j e
    refine ⟨⟨⟨u,(v u w f).1⟩,b⟩,?_⟩
    intro a b x y
    exact (keep_path (G:=onSet G (B i)) (H:=onSet (support G P) (M i))
      (fun u w z _ => (v u w z.2.2).2) (fun _ _ => Iff.rfl) a b).mpr ((c i).2 _ _ x y)
  intro i j e
  obtain ⟨x,y,a,b,f⟩ := h i j e
  exact ⟨⟨x,(v x y f).1⟩,⟨y,(v x y f).2⟩,a,b,f⟩

theorem allowed_ambient (w : allowed (support G P)) (v : ∀ a b, G a b → P a ∧ P b) :
    allowed G := by
  constructor
  · refine fun m => w.1 (reduce_minor m ?_ v)
    intro i
    by_cases p : i = 0
    · subst i; exact ⟨1,by decide⟩
    exact ⟨0,p⟩
  refine fun m => w.2 (reduce_minor m ?_ v)
  intro i
  by_cases p : i.val < 3
  · exact ⟨4,.inl ⟨p,by decide⟩⟩
  exact ⟨0,.inr ⟨by decide,by omega⟩⟩

theorem allowed_image {H : Rel V} (a : allowed H) (v : ∀ x y, G x y → P x ∧ P y)
    (f : Subtype P → V) (u : Inject f)
    (e : ∀ x y, G x.val y.val → H (f x) (f y)) : allowed G :=
  allowed_ambient (a.minor_closed (minor_map f u e)) v

end Reach.DF
