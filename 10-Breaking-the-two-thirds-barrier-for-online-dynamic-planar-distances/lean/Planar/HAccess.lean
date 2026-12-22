module
public import Planar.HStore

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit
variable {K : Nat} {s : Store} {p : Names} {x : Cell} {i j : Nat}

def baseNames : Names := ⟨[],fun _ => 0⟩
theorem start (K : Nat) : Valid K (Store.start K) baseNames := by
  refine ⟨⟨List.nodup_nil,by simp [baseNames],fun _ t => (List.not_mem_nil t).elim,rfl,
    ?_,fun _ t => (List.not_mem_nil t).elim⟩,⟨nil,.inl rfl,rfl⟩,?_,?_,?_,
    fun _ t => (List.not_mem_nil t).elim,fun _ h => (h rfl).elim,
    fun _ t => (List.not_mem_nil t).elim,fun _ h => (h rfl).elim,?_,
    fun _ h => (h rfl).elim,fun _ t => (List.not_mem_nil t).elim⟩
  · intro x y a b _
    simp only [Known,baseNames,List.not_mem_nil,or_false] at a b
    exact a.trans b.symm
  · apply Dict.distinct_map (f:=Nat.pred)
    simpa [Store.start,List.map_map,Function.comp_def] using (List.nodup_range (n:=K))
  · intro i t
    obtain ⟨k,v,rfl⟩ := List.mem_map.mp t
    exact ⟨Nat.succ_pos _,List.mem_range.mp v,fun ⟨_,e,_⟩ => List.not_mem_nil e⟩
  · simp [Store.start,baseNames]
  · intro i
    simp only [Store.start,Names.refs,baseNames,total,hit]
    by_cases h : i = 0 <;> simp [h, Ne.symm]

theorem hit_zero (i : Nat) : hit i 0 = 0 := by simp [hit]

theorem hit_le (i j : Nat) : hit i j ≤ 1 := by unfold hit;split <;> omega

theorem hit_self (h : i ≠ 0) : hit i i = 1 := by simp [hit,h]

theorem hit_ne (h : i ≠ j) : hit i j = 0 := by simp [hit,h]

theorem Frame.out_le (a : Frame) (i) : a.out i ≤ 2 :=
  Nat.add_le_add (hit_le ..) (hit_le ..)

theorem Valid.max_refs (b : Valid K s p) (i : Nat) : s.refs i ≤ 2*K+1 := by
  rw [b.counted]
  have c : p.refs i ≤ 2*p.L.length := total_bound _ (fun _ _ => Frame.out_le ..)
  exact Nat.add_le_add (Nat.le_trans c (Nat.mul_le_mul_left _ (by have := b.capacity;omega))) (hit_le ..)

theorem Valid.absent (b : Valid K s p) (d : i ∈ s.unused) (m : p.knows x) : p.id x ≠ i := by
  rcases m with rfl|m
  · rw [b.null];exact Nat.ne_of_lt (b.available _ d).1
  exact fun y => (b.available _ d).2.2 ⟨_,m,y⟩

theorem Valid.slot_free (b : Valid K s p) (d : i ∈ s.unused) : s.slot i = blank :=
  Classical.byContradiction fun h => (b.available _ d).2.2 (b.alive i h)

theorem Valid.setRoot (b : Valid K s p) (w : p.Holds i) : Valid K (s.assign i) p := by
  refine ⟨b.toShape,w,b.free,b.available,b.capacity,b.slot,b.alive,b.table,b.found,?_,?_,?_⟩
  · intro j
    change s.refs j-hit s.root j+hit i j = _
    rw [b.counted,Nat.add_sub_cancel];rfl
  · intro j h g
    change s.refs j-hit s.root j+hit i j = 0 at g
    by_cases t : s.root = j
    · exact List.mem_cons.mpr (.inl t.symm)
    rw [hit_ne t] at g
    exact List.mem_cons_of_mem _ (b.queued _ h (by omega))
  · intro j k
    rcases List.mem_cons.mp k with rfl|k
    · exact b.root_bound
    exact b.tasks _ k

theorem Valid.child (b : Valid K s p) (h : s.slot i ≠ blank) :
    (s.slot i).l ≤ K ∧ (s.slot i).r ≤ K := by
  obtain ⟨x,m,rfl⟩ := b.alive _ h
  rw [b.slot _ m]
  exact ⟨b.range (b.closed _ m).1,b.range (b.closed _ m).2⟩

theorem Valid.look (b : Valid K s p) (a : Frame) : s.table a ≤ K := by
  by_cases h : s.table a = 0
  · rw [h];exact Nat.zero_le _
  obtain ⟨x,m,rfl⟩ := b.found a h
  rw [b.table _ m];exact b.bound _ m

theorem total_nonzero {T : Type} {L : List T} {f : T → Nat} (h : total f L ≠ 0) :
    ∃ x ∈ L, f x ≠ 0 := by
  apply Classical.byContradiction
  intro d
  exact h (total_zero _ _ (fun x m => Classical.byContradiction fun e => d ⟨x,m,e⟩))

theorem Valid.predecessor (b : Valid K s p) (r : p.knows x)
    (u : s.root = p.id x) (a : s.todo = []) (y : Cell) (m : y ∈ p.L) :
    y = x ∨ ∃ z ∈ p.L, lhs z = y ∨ rhs z = y := by
  have h : s.refs (p.id y) ≠ 0 :=
    fun e => List.not_mem_nil (a ▸ b.queued _ (b.busy m) e)
  by_cases g : p.id x = p.id y
  · exact .inl (b.one _ _ (.inr m) r g.symm)
  rw [b.counted,u,hit_ne g,Nat.add_zero] at h
  obtain ⟨z,v,w⟩ := total_nonzero (f:=fun z => (p.node z).out (p.id y)) (L:=p.L) h
  refine .inr ⟨z,v,?_⟩
  by_cases l : p.id (lhs z) = p.id y
  · exact .inl (b.one _ _ (b.closed _ v).1 (.inr m) l)
  have q : p.id (rhs z) = p.id y := by
    apply Classical.byContradiction
    intro no
    apply w
    change hit (p.id (lhs z)) _ + hit (p.id (rhs z)) _ = 0
    rw [hit_ne l,hit_ne no]
  exact .inr (b.one _ _ (b.closed _ v).2 (.inr m) q)

theorem Valid.empty (b : Valid K s p) (r : p.knows x)
    (u : s.root = p.id x) (a : s.todo = []) {n} (m : arena [] x n) :
    load s p ≤ 2*n := by
  have y := live_bound b.real b.unique m (b.predecessor r u a)
  rw [load,a,List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_left _ y

end Planar.SCPU.Heap
