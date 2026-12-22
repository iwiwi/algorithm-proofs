module
public import Reach.FrameReads

@[expose] public section

/-! Two ordinary interval blocks on the active subsequence, from the two sheets. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

variable {b : Bool} {r : Publish.Range}

def acrossL (c : Frame Nat) (l : List Arc) (v : List Nat) (u b : Bool) : List RowKey :=
  (List.range (c.len (!u))).map fun i =>
    let a := c.port (!u) i
    (a,0,Code.boxes l (localPos (c.port u) v) v.length a b)

def acrossR (c : Frame Nat) (v : List Nat) (u : Bool) : List IndexKey :=
  v.zipIdx.map fun t => (c.port u t.1,0,t.2)

def acrossB (c l v u b) := ranges (acrossL c l v u b) (acrossR c v u)
def between (c l u) :=
  let v := Code.exposed c l u
  Hub.plus (acrossB c l v u false) (acrossB c l v u true)

theorem acrossL_mem (g : Fitted c T) :
    (x,k,r) ∈ acrossL c l v u b ↔
      on c T (!u) x ∧ k=0 ∧ Code.boxes l (localPos (c.port u) v) v.length x b = r := by
  rw [acrossL,List.mem_map]
  constructor
  · rintro ⟨i,t,y⟩
    have p := g.inside _ i (List.mem_range.mp t)
    cases y
    exact ⟨⟨p.1,p.2.1⟩,rfl,rfl⟩
  rintro ⟨z,rfl,rfl⟩
  obtain ⟨w,q⟩ := reverse_index g z
  exact ⟨_,List.mem_range.mpr w,by simp [q]⟩

theorem acrossR_mem :
    (y,k,j) ∈ acrossR c v u ↔
      j < v.length ∧ k=0 ∧ localPos (c.port u) v j = y := by
  rw [acrossR,List.mem_map]
  constructor
  · rintro ⟨⟨i,p⟩,t,e⟩
    cases e
    have h : v[p]? = some i := List.mk_mem_zipIdx_iff_getElem?.mp t
    exact ⟨List.getElem?_eq_some_iff.mp h |>.choose,rfl,by simp [localPos,point,h]⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨(point v j,j),List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [point_eq z,List.getElem?_eq_getElem z]),rfl⟩

theorem acrossB_link (g : Fitted c T) :
    Hub.link (acrossB c l v u b) x y ↔ on c T (!u) x ∧ ∃ j, j < v.length ∧
      Extract.span (samples c (graph l) u v x b) j ∧ localPos (c.port u) v j = y := by
  simp only [acrossB,ranges_ok,acrossL_mem g,acrossR_mem,Code.limits_eq]
  constructor
  · rintro ⟨k,r,j,⟨a,_,rfl⟩,⟨e,_,t⟩,z⟩
    exact ⟨a,j,e,(contains_span (bound_spec ..) _).mp z,t⟩
  rintro ⟨a,j,e,t,z⟩
  exact ⟨0,_,j,⟨a,rfl,rfl⟩,⟨e,rfl,z⟩,(contains_span (bound_spec ..) _).mpr t⟩

theorem between_link (g : Drawn c T E) (h : Cert E (graph l) T) (u : Bool) :
    Hub.link (between c l u) x y ↔ betweenSides c T E (!u) u x y := by
  classical
  rw [←bridge_reads g h u]
  simp only [between,Code.exposed_eq g.toFitted,Hub.link_plus,acrossB_link g.toFitted,
    hit,target,bridge]
  by_cases e : on c T (!u) x
  · simp only [ite_eq_left e]
    simp only [e,true_and,in_span,localPos]
    constructor
    · rintro (⟨j,a,w,k⟩|⟨j,a,w,k⟩)
      · exact ⟨_,a,⟨false,w⟩,k⟩
      exact ⟨_,a,⟨true,w⟩,k⟩
    rintro ⟨j,a,⟨(_|_),w⟩,k⟩
    · exact .inl ⟨_,a,w,k⟩
    exact .inr ⟨_,a,w,k⟩
  simp [e,Linear.used]

theorem within_link (g : Drawn c T E) (h : Cert E (graph l) T) (u : Bool) :
    Hub.link (within (c.len u) (c.port u) l) x y ↔ betweenSides c T E u u x y := by
  rw [within,wires_ok]
  simp only [diagonal_ok (Code.sourceRows g h u)]
  constructor
  · rintro ⟨i,j,rfl,rfl,d,e,t⟩
    obtain ⟨a,b,_⟩ := g.inside u i d
    obtain ⟨p,q,_⟩ := g.inside u j e
    exact ⟨⟨a,b⟩,⟨p,q⟩,(h.proj _ _ a p).mpr t⟩
  rintro ⟨d,e,t⟩
  obtain ⟨a,b⟩ := reverse_index g.toFitted d
  obtain ⟨p,q⟩ := reverse_index g.toFitted e
  exact ⟨_,_,b,q,a,p,by rw [b,q]; exact (h.proj _ _ d.1 e.1).mp t⟩

end Reach.Sweeps
