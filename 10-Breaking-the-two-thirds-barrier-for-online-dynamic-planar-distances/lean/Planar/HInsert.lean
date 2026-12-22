module
public import Planar.HAccess

@[expose] public section

noncomputable section
namespace Planar.SCPU.Heap
open Cell Credit QCircuit
open scoped Classical
variable {K : Nat} {s : Store} {p : Names} {x y : Cell} {i j : Nat} {rest : List Nat}

def Names.plus (p : Names) (x : Cell) (i : Nat) := Names.mk (x::p.L) (patch p.id x i)

theorem Names.freshId {p : Names} {x : Cell} {i : Nat} : (p.plus x i).id x = i := ite_eq_left rfl

structure Add (K : Nat) (s : Store) (p : Names) (x : Cell) (i : Nat) (rest : List Nat) : Prop where
  good : Valid K s p
  nonempty : x ≠ nil
  edge : p.edge x
  fresh : x ∉ p.L
  avail : s.unused = i::rest

namespace Add
variable (u : Add K s p x i rest)
include u

theorem free : i ∈ s.unused := by rw [u.avail];exact List.mem_cons_self
theorem limit : i ≤ K := (u.good.available _ u.free).2.1

theorem old (h : p.knows y) : y ≠ x :=
  fun e => by subst y;exact h.elim u.nonempty u.fresh

theorem keep : p.extendsTo (p.plus x i) := by
  intro y m
  exact ⟨m.expand (List.subset_cons_of_subset _ (List.Subset.refl _)),ite_eq_right (u.old m)⟩

theorem one : Separates (p.plus x i).L (p.plus x i).id := by
  have eq (y) (m : (p.plus x i).knows y) : y = x ∨ p.knows y := by
    rcases m with rfl|m
    · exact .inr (.inl rfl)
    exact (List.mem_cons.mp m).imp_right Or.inr
  intro y z a b k
  rcases eq y a with rfl|m <;> rcases eq z b with t|n
  · exact t.symm
  · rw [Names.freshId,(u.keep _ n).2] at k
    exact (u.good.absent u.free n k.symm).elim
  · subst z
    rw [(u.keep _ m).2,Names.freshId] at k
    exact (u.good.absent u.free m k).elim
  rw [(u.keep _ m).2,(u.keep _ n).2] at k
  exact u.good.one _ _ m n k

theorem shape : Shape K (p.plus x i) := by
  have b := u.good
  refine ⟨List.nodup_cons.mpr ⟨u.fresh,b.unique⟩,
    fun h => (List.mem_cons.mp h).elim (Ne.symm u.nonempty) b.real,?_,
    (u.keep _ (.inl rfl)).2.trans b.null,u.one,?_⟩
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact u.keep.edge u.edge
    exact u.keep.edge (b.closed _ m)
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · rw [Names.freshId];exact u.limit
    rw [(u.keep _ (.inr m)).2];exact b.bound _ m

theorem refs (j : Nat) :
    (p.plus x i).refs j = (p.node x).out j + p.refs j := by
  change total (fun y => ((p.plus x i).node y).out j) (x::p.L) = _ + _
  rw [total,u.keep.node u.edge]
  exact congrArg (_+·) (total_congr _ _ _ (fun y m =>
    congrArg (fun f : Frame => f.out j) (u.keep.node (u.good.closed _ m))))

theorem same (h : y ∈ p.L) : p.node y ≠ p.node x :=
  fun e => u.old (.inr h) (u.good.one.node (u.good.closed y h) u.edge e)

theorem valid : Valid K (s.install i rest (p.node x)) (p.plus x i) := by
  have b := u.good
  have f := b.free
  rw [u.avail,List.nodup_cons] at f
  refine ⟨u.shape,?_,f.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨y,m,e⟩ := b.main
    exact ⟨y,(u.keep _ m).1,(u.keep _ m).2.trans e⟩
  · intro j m
    have d : j ∈ s.unused := by rw [u.avail];exact List.mem_cons_of_mem _ m
    obtain ⟨a,c,v⟩ := b.available _ d
    refine ⟨a,c,?_⟩
    rintro ⟨y,h,e⟩
    rcases List.mem_cons.mp h with rfl|h
    · rw [Names.freshId] at e;exact f.1 (e.symm ▸ m)
    rw [(u.keep _ (.inr h)).2] at e;exact v ⟨y,h,e⟩
  · have g := b.capacity
    rw [u.avail,List.length_cons] at g
    change (x::p.L).length+rest.length = K
    rw [List.length_cons];omega
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · rw [Names.freshId,u.keep.node u.edge];exact ite_eq_left rfl
    rw [(u.keep _ (.inr m)).2,u.keep.node (b.closed _ m)]
    exact (ite_eq_right (b.absent u.free (.inr m))).trans (b.slot _ m)
  · intro j h
    by_cases d : j = i
    · subst j;exact ⟨x,List.mem_cons_self,Names.freshId⟩
    have y : s.slot j ≠ blank := by
      simpa only [Store.install,patch,ite_eq_right d] using h
    obtain ⟨z,m,e⟩ := b.alive _ y
    exact ⟨z,List.mem_cons_of_mem _ m,(u.keep _ (.inr m)).2.trans e⟩
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · rw [Names.freshId,u.keep.node u.edge];exact ite_eq_left rfl
    rw [(u.keep _ (.inr m)).2,u.keep.node (b.closed _ m)]
    exact (ite_eq_right (u.same m)).trans (b.table _ m)
  · intro a h
    by_cases d : a = p.node x
    · subst a;exact ⟨x,List.mem_cons_self,u.keep.node u.edge⟩
    have y : s.table a ≠ 0 := by simpa only [Store.install,patch,ite_eq_right d] using h
    obtain ⟨z,m,e⟩ := b.found _ y
    exact ⟨z,List.mem_cons_of_mem _ m,(u.keep.node (b.closed _ m)).trans e⟩
  · intro j
    simp only [Store.install,b.counted,u.refs];omega
  · intro j h w
    by_cases d : j = i
    · exact List.mem_cons.mpr (.inl d)
    have v : s.slot j ≠ blank := by simpa only [Store.install,patch,ite_eq_right d] using h
    exact List.mem_cons_of_mem _ (b.queued _ v (Nat.eq_zero_of_add_eq_zero_right w))
  · intro j h
    rcases List.mem_cons.mp h with rfl|h
    · exact u.limit
    exact b.tasks _ h

end Add
end Planar.SCPU.Heap
