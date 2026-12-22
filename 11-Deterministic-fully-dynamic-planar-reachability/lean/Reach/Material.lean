module
public import Reach.ListGraph

@[expose] public section

/-! A conditional geometric merge all the way to an explicitly bounded list
of arcs. The proof does not require a planar drawing of the input codes. -/
namespace Reach.Contours
open Signs _root_.Reach.Dyadic Assembly

variable {T : PredV Nat} {c : Frame Nat}
    {L : List (Slice Nat)} {a b : Nat} {R : Rel Nat} {base : Nat}
    {E H : Net Nat} {field : Nat → Bool → Bool → Publish.Range}

def emit (c : Frame Nat) (L : List (Slice Nat)) (base : Nat)
    (field : Nat → Bool → Bool → Publish.Range) : List Arc :=
  terminals c L base (layout c field) ++ internal c L base

theorem materialize (g : Fitted c T) (p : Plan c T L a b R)
    (base : Nat) (field : Nat → Bool → Bool → Publish.Range) :
    graph (emit c L base field) = installed c L base field := by
  funext s t
  apply propext
  rw [graph,emit,List.mem_append,source_correct g p,
     internal_correct c L base (layout c field)]
  change _ ↔ Segments.incoming _ _ _ _ ∨ (Segments.Below _ _ _ ∧ s.2 = t.2)
  cases s.2 <;> cases t.2 <;> simp

def work (k : Nat) := (1+4*(k.log2+1))*3
def budget (k : Nat) := work k*(64*k.log2+136)*k + 24*k

theorem depth_le {z : Slice Nat} (h : Fine c T z) :
    depth z ≤ (total c).log2+1 := by
  have bound : z.cells.length ≤ (List.range (c.len z.dest)).length :=
    Same.smaller h.sorted.nodup (fun i m => List.mem_range.mpr (h.sorted.valid _ m))
  rw [List.length_range] at bound
  exact Nat.succ_le_succ (lg_mono (Nat.le_trans bound (each_part _ _)))

theorem block_bound (p : Plan c T L a b R) (base : Nat) (d : Publish.Layout Nat)
    (x : Nat) (i : Fin L.length) :
    (toBlock c L base d x i).length ≤ work (total c)*((L.get i).bands x).length := by
  have t := depth_le (p.slices _ (L.get_mem i))
  apply flat_bound
  intro e _
  have k : (parts (blocks c L base) d x i e.1 e.2).length = 3 := rfl
  unfold work
  rw [← k]
  apply flat_bound
  intro s _
  rw [selectedLinks,List.length_map]
  exact Nat.le_trans (Segments.per_request _ _ _ _) (by omega)

theorem source_size (p : Plan c T L a b R) (base : Nat) (d : Publish.Layout Nat)
    (x : Nat) : (fromSource c L base d x).length ≤ work (total c)*b := by
  have k := p.requests x
  rw [fromSource,List.length_flatMap]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ k)
  rw [load,← index_map L (fun s => (s.bands x).length)]
  exact weighted_sum _ _ _ _ (fun i _ => block_bound p _ _ _ i)

theorem size (p : Packed c T E base L field) :
    (emit c L base field).length ≤ budget (total c) := by
  have l := flat_bound (labels c) (fromSource c L base (layout c field))
      (work (total c)*(64*(total c).log2+136)) (fun x _ => source_size p.table _ _ x)
  rw [labels_size] at l
  unfold budget
  rw [emit,List.length_append]
  refine Nat.add_le_add l ?_
  exact Nat.le_trans (internal_size _ _ _) (by have := p.space; omega)

def limited (T : PredV Nat) (base k : Nat) (A : List Arc) :=
  ∀ v w j, (v,w,j) ∈ A →
    (T v ∨ (base ≤ v ∧ v < base+12*k)) ∧ (T w ∨ (base ≤ w ∧ w < base+12*k))

theorem endpoints (g : Fitted c T) (p : Packed c T E base L field) :
    limited T base (total c) (emit c L base field) := by
  have ok (i : Fin L.length) e (m : e ∈ Dyadic.all (depth (L.get i)) 0) :
      base ≤ reserve base L i e ∧ reserve base L i e < base+12*total c := by
    obtain ⟨t,r⟩ := reserve_limit base m
    have := p.space
    exact ⟨t,by omega⟩
  intro v w j m
  rw [emit,List.mem_append,source_correct g p.table,
    internal_correct c L base (layout c field)] at m
  rcases m with ⟨i,l,r,e,⟨u,z,m,_⟩,sel,rfl⟩|⟨k,_⟩
  · exact ⟨.inl ((p.table.slices _ (L.get_mem i)).valid _ _ _ m),
      .inr (ok i e (in_tree sel))⟩
  · cases k with
    | @child i d b m e =>
      exact ⟨.inr (ok i d m),.inr (ok i b (Dyadic.closed _ _ m e))⟩
    | @link i u m l =>
      have a := (p.table.slices _ (L.get_mem i)).sorted
      exact ⟨.inr (ok i _ m),.inl (g.inside _ _ (a.valid _ (Same.point_mem l))).1⟩

theorem compact (g : Drawn c T E) (h : Cert E H T) (free : ∀ x, T x → x < base) :
    ∃ A : List Arc, A.length ≤ budget (total c) ∧ limited T base (total c) A ∧
      Cert E (graph A) T := by
  obtain ⟨L,field,p⟩ := repack g h free
  exact ⟨_,size p,endpoints g.toFitted p,by rw [materialize g.toFitted p.table]; exact p.cert⟩

theorem combine {I : Type} {P Q : I → Net Nat} {A B : I → PredV Nat} {U : PredV Nat}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet U))
    (privateNodes : Cover Q (fun i => liftSet (B i)) (liftSet U))
    (pieces : ∀ i, Cert (P i) (Q i) U) (keep : ∀ x, T x → U x)
    (f : Nat → Bool) (g : Drawn c T (gauge f (join P))) (free : ∀ x, T x → x < base) :
    ∃ out : List Arc, out.length ≤ budget (total c) ∧ limited T base (total c) out ∧
      Cert (gauge f (join P)) (graph out) T :=
  compact g (((glue physical privateNodes pieces).restrict keep).rebase f) free

end Reach.Contours
