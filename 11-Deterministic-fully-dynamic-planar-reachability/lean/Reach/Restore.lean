module
public import Reach.Shelf

@[expose] public section

/-! Archive repair charged to the unexpanded hierarchy. The
resulting records can themselves serve as the next catalogue. -/
namespace Reach.Thirds
open Flux Tape Archive Cost Model
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {t : PredV E} {L : List E} {r : Dart E → Dart E}
    {U : List V} {D : List F} {B n k c i H : Nat} {j : Point V E → Nat}
    {dir : Signal (Dart E)} {bank : Cache} {dirty : PredV Nat}

variable {old : Cache} {marked : PredV Nat}

def Metered (v : VertexTree V) (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E)
    (U : List V) (L : List E) (j : Point V E → Nat) (B n : Nat) (dir : Signal (Dart E))
    (old bank : Cache) (marks : List Nat) (H : Nat) :=
  ∃ (R : Panel (numberedEdges p j) (side d) (rot r) (rails L))
    (h : Archive (arrows p j dir) B (arena n) R) (f visits vol : Nat),
    h.layout = v.expand p j ∧ Repair bank h f visits vol ∧
    f ≤ mergeCount old (dirt marks (v.display j)) (v.display j) ∧
    h.height = v.height ∧ h.nodes+1 = 2*U.length ∧ bound n 1 1 (factorBytes H) 3 h.payload ∧
    ∀ x y,
      let src := source (numberedEdges p j) (enable dir)
      bound n 1 2 (2*speed H) 4 (h.service src (j (.inl x)) (j (.inl y))) ∧
      (h.evaluate src (j (.inl x)) (j (.inl y)) = true ↔ Path (graphOf p dir) x y)

theorem metered (v : VertexTree V) (h : v.valid p t) (top : v.set = ones)
    (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (span : ∀ e, Path (links p t) (p e).1 (p e).2)
    (inj : Inject j) (small : ∀ x, j x < B) (cap : Width p t (arena n)) (size : U.length ≤ n)
    (height : v.height+1 ≤ H*scale n 1) (ok : Consistent old) {marks : List Nat}
    (mark : ∀ x, marked x → x ∈ marks)
    (access : Welcome p d r L dir j ones B (arena n) old bank marked dirty) :
    Metered v p d r U L j B n dir old bank marks H := by
  have thin : arena n ≤ 13*radius n := Nat.le_refl _
  have leaf : 3 ≤ arena n := by have := radius_pos n; unfold arena; omega
  obtain ⟨R,code,g⟩ := v.prepare h s o ne all sub span inj small leaf cap
  have f := access.matchesOn
  rw [← top,← VertexTree.display_area] at f
  have part := v.split inj h
  have fresh := Nat.le_trans (f.transfer part)
    (Nat.le_trans (part.events old mark)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Tape.charges ok _) _)))
  rw [VertexTree.as_image inj] at fresh
  have scope : inside (v.expand p j).area (VertexTree.labels p j ones) := by
    rw [VertexTree.root,top]; exact fun _ z => z
  obtain ⟨P,a,vis,vol,eq,trace⟩ := repair_with access.access g scope (directed _ _)
    (co_connected s.dualConnected)
  have live := g.root.symm.trans ((congrArg Layout.area eq.symm).trans a.layout_area)
  have c' : Encodes (p := ends p) (area p ones) j P := by
    rw [top] at code
    exact ⟨fun x => by rw [← live,code.tag],fun x h => code.back x
      (show R.area x = true from live.symm ▸ h)⟩
  obtain ⟨x,_⟩ := s.vertices.root
  obtain ⟨_,model⟩ := root_model inj P c' dir x
  have hit (x : V) : P.openSet (j (.inl x)) := (c'.tag _).trans rfl
  have edges := Nat.le_trans (counts s sub).1 (Nat.mul_le_mul_left _ size)
  have labels : (v.expand p j).leaves = U.length := by
    rw [v.size s.vertices h,top]
    exact List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)
  obtain ⟨tall,tips⟩ := a.layout_size
  rw [eq,VertexTree.depth] at tall
  rw [eq,labels] at tips
  have space := a.space
  rw [rails_size,show 2*(3*L.length) = 6*L.length by omega,← tall] at space
  refine ⟨_,a,_,vis,vol,eq,trace,fresh,
    tall.symm,by rw [a.nodes_le,tips],bound_down (generic_linear height thin edges) space,?_⟩
  intro y z
  have q := a.serve (source _ _) model hit y z
  rw [← tall] at q
  exact ⟨bound_down (generic_root height thin) q.1,q.2⟩

theorem restore (v : VertexTree V) (h : v.valid p t) (top : v.set = ones)
    (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (span : ∀ e, Path (links p t) (p e).1 (p e).2)
    (inj : Inject j) (small : ∀ x, j x < B) (cap : Width p t (arena n)) (size : U.length ≤ n)
    (height : v.height+1 ≤ H*scale n 1) (ok : Consistent old) (mark : Budget marked k)
    (access : Welcome p d r L dir j ones B (arena n) old bank marked dirty)
    (changes : edits old (v.display j) + k ≤ c*scale n i) :
    Done v p d r U L j B n dir bank H c i := by
  obtain ⟨marks,len,allMarks⟩ := mark
  obtain ⟨R,a,f,vis,vol,eq,trace,bill,correct⟩ :=
    metered v h top s o ne all sub span inj small cap size height ok allMarks access
  have high : (v.display j).height+1 ≤ H*scale n 1 := by rw [VertexTree.display_depth]; exact height
  have charge : edits old (v.display j) + dirt marks (v.display j) ≤ c*scale n i :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (List.length_filter_le _ _) len) _) changes
  obtain ⟨seen,amount⟩ := trace.charges
  have thin : arena n ≤ 13*radius n := Nat.le_refl _
  exact ⟨_,_,_,_,_,eq,trace,service_estimate thin high charge bill seen amount,correct⟩

end Reach.Thirds
