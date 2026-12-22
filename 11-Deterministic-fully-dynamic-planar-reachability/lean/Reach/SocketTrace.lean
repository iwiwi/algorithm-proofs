module
public import Reach.SocketNames

@[expose] public section

/-! Exact path correspondence for the materialized graph, also allowing orphan incidences with no outgoing or no incoming mate. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}

def Pending (l : List Arc) (L : List Mesh) (p q : Sheet Nat) :=
  ∃ W i b j u a, (W,i) ∈ L.zipIdx ∧ q.1 = hidden i b j ∧
    (u,j) ∈ (channel W b).1 ∧ b = (a ^^ q.2) ∧ Path (union l L) p (safe u,a)

theorem pending_not (t : Pending l L p q) : ¬real q.1 := by
  obtain ⟨_,_,_,_,_,_,_,e,_⟩ := t
  rw [e]
  exact not_real _ _ _

theorem finish_pending (h : Pure (union l L)) (r : Pending l L p q)
    (m : (W,i) ∈ L.zipIdx) (z : (x,j) ∈ (channel W b).2)
    (a : hidden i b j = q.1) (e : safe x = t.1) (s : false = (q.2 ^^ t.2)) :
    Path (union l L) p t := by
  obtain ⟨U,k,d,g,u,c,M,A,y,eq,path⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := hidden_inj (a.trans A)
  obtain rfl := zip_same M m
  have v : Hub.link (channel U b) u x := ⟨_,y,z⟩
  obtain ⟨lft,rgt⟩ := link_real h (zip_sub m) v
  rw [safe_id lft] at path
  rw [safe_id rgt] at e
  have f : q.2 = t.2 := by simpa using s
  rw [f] at eq
  apply path.step
  right
  refine ⟨_,zip_sub m,?_⟩
  change Hub.link (channel U (c ^^ t.2)) u t.1
  rwa [←eq,←e]

theorem trace (h : Pure (union l L)) (z : real p.1) (r : Path (graph (assemble l L)) p q) :
    (real q.1 ∧ Path (union l L) p q) ∨ Pending l L p q := by
  induction r with
  | nil => exact .inl ⟨z,.nil⟩
  | @step q t _ a ih =>
    rcases assembled.mp a with d|⟨W,i,m,b,e⟩
    · obtain ⟨x,y⟩ := h q t (.inl d)
      exact .inl ⟨y,(ih.resolve_right (fun r => pending_not r x)).2.step (.inl d)⟩
    rcases (links_iff ..).mp e with ⟨u,j,k,w,g,r⟩|⟨v,j,k,w,g,r⟩
    · have f : real q.1 := w ▸ real_safe u
      have y := (ih.resolve_right (fun r => pending_not r f)).2
      exact .inr ⟨W,i,b,j,u,q.2,m,g.symm,k,r,by rw [w]; exact y⟩
    have f : ¬real q.1 := w ▸ not_real i b j
    exact .inl ⟨g ▸ real_safe v,finish_pending h (ih.resolve_left (fun y => f y.1)) m k w g r⟩

theorem expand_edge (h : Pure (union l L)) (a : union l L p q) :
    Path (graph (assemble l L)) p q := by
  obtain ⟨x,y⟩ := h _ _ a
  rcases a with d|⟨W,m,j,e,f⟩
  · exact .edge (assembled.mpr (.inl d))
  obtain ⟨i,z⟩ := zip_at m
  let b := p.2 ^^ q.2
  let t : Sheet Nat := (hidden i b j,q.2)
  have r : graph (assemble l L) p t :=
    assembled.mpr (.inr ⟨W,i,z,b,(links_iff ..).mpr (.inl ⟨_,j,e,safe_id x,rfl,rfl⟩)⟩)
  exact (Path.edge r).step (assembled.mpr (.inr ⟨W,i,z,b,(links_iff ..).mpr
    (.inr ⟨_,j,f,rfl,safe_id y,by simp [t]⟩)⟩))

theorem signed_paths (h : Pure (union l L)) (a : real p.1) (b : real q.1) :
    Path (union l L) p q ↔ Path (graph (assemble l L)) p q :=
  ⟨fun t => t.expand (fun _ _ => expand_edge h),
    fun r => ((trace h a r).resolve_right (fun m => pending_not m b)).2⟩

end Reach.Sockets
