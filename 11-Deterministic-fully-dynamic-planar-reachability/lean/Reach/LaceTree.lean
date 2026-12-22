module
public import Reach.LaceStar

@[expose] public section

/-! A tree decomposition of the actual drawing by ancestor paths. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable (c : Drawing G)

variable {c} {a : V} {i j : c.X} (s : Span G T r d)
include s

theorem along_tree (b : c.p i = a) {v} (h : Path T a v) (l : c.p j = v) :
    Path (walk c T a) i j := by
  have k : Path T a (c.p i) := b.symm ▸ (Path.nil : Path T a a)
  induction h generalizing j with
  | nil => exact star_walk s k (b.trans l.symm)
  | @step u v p e ih =>
    obtain ⟨w,_,g,f⟩ := (c.joins _ _).mp (s.sub e)
    have w1 : Path T a (c.p w) := g.symm ▸ p
    have w2 : Path T a (c.p (c.s.t w)) := f.symm ▸ p.step e
    exact ((ih g).trans (mate_walk s w1)).trans (star_walk s w2 (f.trans l.symm))

theorem toward (b : c.p i = a) (h : side c T a j) : Path (walk c T a) i j := by
  rcases h with h|h
  · exact along_tree s b h rfl
  have k := mate_walk (i:=c.s.t j) s h
  rw [c.s.inv] at k
  exact (along_tree s b h rfl).trans k

theorem cover_walk (b : c.p i = a) (h : cover c T a j) : Path (walk c T a) i j := by
  rcases h with h|h
  · exact toward s b h
  exact (toward s b h).trans (retrace (follow_face
    ((orb_eq c.s.face_inj).mp (pick_eq (Orbit c.s.face) j).symm) h))

theorem lace_tree [Listed V] : TightTree (lace c T) := by
  refine ⟨?_,Nat.lt_of_succ_le (Nat.le_of_eq (lace_count c s))⟩
  intro x y
  obtain ⟨i,b⟩ := (c.at_iff r).mp s.tree.root
  have p := along_tree s b (s.tree.spans _ (c.present x)) rfl
  have q := along_tree s b (s.tree.spans _ (c.present y)) rfl
  exact ((retrace p).trans q).expand fun _ _ e => .edge e.2.2

def locus (c : Drawing G) (T : Rel V) (P : PredV V) :=
  fun i => ∃ v, P v ∧ cover c T v i

variable {P : PredV V}

theorem reach_locus (b : c.p i = a) (l : P a) (g : cover c T a j) :
    Path (within (full (lace c T)) (locus c T P)) i j :=
  (cover_walk s b g).expand (fun _ _ e => .edge ⟨⟨_,l,e.1⟩,⟨_,l,e.2.1⟩,e.2.2⟩)

theorem across_locus (b : c.p i = a) {v} (l : P a) (h : Path (within G P) a v)
    (g : cover c T v j) : Path (within (full (lace c T)) (locus c T P)) i j := by
  induction h generalizing j with
  | nil => exact reach_locus s b l g
  | @step x y p e ih =>
    obtain ⟨w,_,f,t⟩ := (c.joins _ _).mp e.2.2
    have k : cover c T x (c.s.t w) := .inl (side.flip (.inl (f.symm ▸ Path.nil)))
    exact (ih k).trans (reach_locus s t e.2.1 g)

theorem locus_connected (live : ∀ v, P v → endAt G v)
    (h : ∀ x y, P x → P y → Path (within G P) x y)
    (f : locus c T P i) (g : locus c T P j) :
    Path (within (full (lace c T)) (locus c T P)) i j := by
  obtain ⟨x,u,k⟩ := f
  obtain ⟨y,v,q⟩ := g
  obtain ⟨w,t⟩ := (c.at_iff x).mp (live _ u)
  have a := reach_locus s t u k
  exact (back (fun _ _ e => ⟨e.2.1,e.1,wire.swap e.2.2⟩) a).trans
    (across_locus s t u (h _ _ u v) q)

end Reach.Paths
