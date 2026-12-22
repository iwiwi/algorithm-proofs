module
public import Reach.VertexGuide

@[expose] public section

/-! Repair on a current component at a stable physical address
assignment. The input tree can be any tree with the cluster property.
Queries are on the original vertices of the component. -/
namespace Reach.Thirds
open Flux Tape Archive Cost Model
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {t : PredV E} {L : List E} {r : Dart E → Dart E}
    {U : List V} {D : List F} {B n k c i H : Nat} {j : Point V E → Nat}
    {dir : Signal (Dart E)} {bank : Cache} {dirty : PredV Nat}

abbrev arena (n : Nat) := 13*radius n
abbrev numberedEdges (p : Ends V E) (j : Point V E → Nat) := relabel (ends p) j
abbrev arrows (p : Ends V E) (j : Point V E → Nat) (dir : Signal (Dart E)) :=
  atEdge (numberedEdges p j) (enable dir)

def FitsBank (v : VertexTree V) (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (L : List E) (j : Point V E → Nat) (B n : Nat) (dir : Signal (Dart E))
    (bank : Cache) (dirty : PredV Nat) :=
  Accessible (numberedEdges p j) (side d) (rot r) (rails L) (arrows p j dir)
    B (arena n) bank dirty (v.expand p j).area

def Done (v : VertexTree V) (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (U : List V) (L : List E) (j : Point V E → Nat) (B n : Nat) (dir : Signal (Dart E))
    (bank : Cache) (H c i : Nat) :=
  ∃ (R : Panel (numberedEdges p j) (side d) (rot r) (rails L))
    (h : Archive (arrows p j dir) B (arena n) R) (f visits vol : Nat),
    h.layout = v.expand p j ∧ Repair bank h f visits vol ∧
    bound n 1 2 (2*(1+H*c*2400000)) (1+i+2) (visits+vol) ∧
    h.height = v.height ∧ h.nodes+1 = 2*U.length ∧ bound n 1 1 (factorBytes H) 3 h.payload ∧
    ∀ x y,
      let src := source (numberedEdges p j) (enable dir)
      bound n 1 2 (2*speed H) 4 (h.service src (j (.inl x)) (j (.inl y))) ∧
      (h.evaluate src (j (.inl x)) (j (.inl y)) = true ↔ Path (graphOf p dir) x y)

theorem apply_repair (v : VertexTree V) (h : v.valid p t) (top : v.set = ones)
    (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (span : ∀ e, Path (links p t) (p e).1 (p e).2)
    (inj : Inject j) (small : ∀ x, j x < B) (cap : Width p t (arena n)) (size : U.length ≤ n)
    (height : v.height+1 ≤ H*scale n 1) (ok : Consistent bank) (mark : Budget dirty k)
    (access : FitsBank v p d r L j B n dir bank dirty)
    (changes : edits bank (v.expand p j) + k ≤ c*scale n i) :
    Done v p d r U L j B n dir bank H c i := by
  have thin : arena n ≤ 13*radius n := Nat.le_refl _
  have leaf : 3 ≤ arena n := by have := radius_pos n; unfold arena; omega
  obtain ⟨R,code,g⟩ := v.prepare h s o ne all sub span inj small leaf cap
  obtain ⟨P,a,f,vis,vol,eq,trace,fresh,seen,amount,tall,nodes,space,solve⟩ :=
    repair_certified access ok g (directed _ _) (co_connected s.dualConnected) mark
  have high : (v.expand p j).height+1 ≤ H*scale n 1 := by rw [VertexTree.depth]; exact height
  have live := g.root.symm.trans ((congrArg Layout.area eq.symm).trans a.layout_area)
  have c' : Encodes (p := ends p) (area p ones) j P := by
    rw [top] at code
    exact ⟨fun x => by rw [← live,code.tag],fun x h => code.back x
      (show R.area x = true from live.symm ▸ h)⟩
  obtain ⟨x,_⟩ := s.vertices.root
  obtain ⟨_,model⟩ := root_model inj P c' dir x
  have hit (x : V) : (v.expand p j).area (j (.inl x)) = true := by
    rw [g.root,live,c'.tag]; rfl
  have edges := Nat.le_trans (counts s sub).1 (Nat.mul_le_mul_left _ size)
  have labels : (v.expand p j).leaves = U.length := by
    rw [v.size s.vertices h,top]
    exact List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)
  have space' : a.payload ≤ storageMax (v.expand p j).height (arena n) L.length := by
    rw [rails_size,show 2*(3*L.length) = 6*L.length by omega] at space
    exact space
  refine ⟨_,a,f,vis,vol,eq,trace,service_estimate thin high changes fresh seen amount,
    tall.trans (v.depth),by rw [nodes,labels],bound_down (generic_linear high thin edges) space',?_⟩
  intro y z
  have q := solve (source _ _) _ _ (hit y) (hit z)
  exact ⟨bound_down (generic_root high thin) q.1,q.2.trans (model.iff y z).symm⟩

end Reach.Thirds
