module
public import Planar.HGrowth

@[expose] public section

noncomputable section
namespace Planar.SCPU.Heap
open Cell Credit QCircuit
open scoped Classical
variable {K : Nat} {s : Store} {p : Names} {x y : Cell} {ds : List Nat} {i j : Nat}

def Names.drop (p : Names) (x : Cell) : Names := ⟨p.L.erase x,p.id⟩

theorem Names.refs_eq (m : x ∈ p.L) (i : Nat) :
    p.refs i = (p.node x).out i + (p.drop x).refs i :=
  total_perm (List.perm_cons_erase m) _

structure Dead (K : Nat) (s : Store) (p : Names) (x : Cell) (ds : List Nat) : Prop where
  valid : Valid K s p
  mem : x ∈ p.L
  stack : s.todo = p.id x::ds
  zero : s.refs (p.id x) = 0

namespace Dead
variable (d : Dead K s p x ds)
include d

theorem noRoot : s.root ≠ p.id x := by
  intro e
  have h := d.zero
  rw [d.valid.counted,e,hit_self (d.valid.positive d.mem)] at h
  omega

theorem noLinks (v : y ∈ p.L) : lhs y ≠ x ∧ rhs y ≠ x := by
  have h := d.zero
  rw [d.valid.counted,Names.refs_eq v,Frame.out] at h
  have e := hit_self (d.valid.positive d.mem)
  change hit (p.id (lhs y)) _ + hit (p.id (rhs y)) _ + _ + _ = 0 at h
  constructor
  · intro r;rw [r,e] at h;omega
  intro r;rw [r,e] at h;omega

theorem remains : y ∈ (p.drop x).L ↔ y ≠ x ∧ y ∈ p.L :=
  d.valid.unique.mem_erase_iff

theorem known (v : p.knows y) (n : y ≠ x) : (p.drop x).knows y :=
  v.imp_right (fun m => d.remains.mpr ⟨n,m⟩)

theorem part : (p.drop x).L ⊆ p.L := fun _ h => (d.remains.mp h).2

theorem shape : Shape K (p.drop x) := by
  have b := d.valid
  refine ⟨b.unique.erase _,fun h => b.real (d.part h),?_,b.null,?_,
    fun _ h => b.bound _ (d.part h)⟩
  · intro z m
    have k := b.closed _ (d.part m)
    have n := d.noLinks (d.part m)
    exact ⟨d.known k.1 n.1,d.known k.2 n.2⟩
  exact fun _ _ a c => b.one _ _ (a.expand d.part) (c.expand d.part)

theorem main : (p.drop x).Holds s.root := by
  obtain ⟨z,m,q⟩ := d.valid.main
  exact ⟨z,d.known m (fun h => d.noRoot (q.symm.trans (congrArg p.id h))),q⟩

theorem distinct (m : y ∈ (p.drop x).L) : p.id y ≠ p.id x :=
  fun h => (d.remains.mp m).1 (d.valid.ident (d.part m) d.mem h)

theorem length : p.L.length = (p.drop x).L.length+1 :=
  (List.perm_cons_erase d.mem).length_eq

theorem free : p.id x ∉ s.unused :=
  fun h => (d.valid.available _ h).2.2 ⟨_,d.mem,rfl⟩

theorem released : Valid K (s.release (p.id x) ds) (p.drop x) := by
  have b := d.valid
  have l := b.slot _ d.mem
  refine ⟨d.shape,d.main,List.nodup_cons.mpr ⟨d.free,b.free⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Nat.pos_of_ne_zero (b.positive d.mem),b.bound _ d.mem,
        fun ⟨y,h,e⟩ => d.distinct h e⟩
    have c := b.available _ m
    exact ⟨c.1,c.2.1,fun ⟨y,h,e⟩ => c.2.2 ⟨y,d.part h,e⟩⟩
  · change _+(p.id x::s.unused).length = K
    rw [List.length_cons]
    have := d.length;have := b.capacity;omega
  · intro y m
    change patch s.slot (p.id x) blank (p.id y) = p.node y
    rw [patch,ite_eq_right (d.distinct m),b.slot _ (d.part m)]
  · intro i h
    change patch s.slot (p.id x) blank i ≠ blank at h
    have t : i ≠ p.id x := fun e => h (ite_eq_left e)
    rw [patch,ite_eq_right t] at h
    obtain ⟨y,m,e⟩ := b.alive _ h
    exact ⟨y,d.remains.mpr ⟨fun u => t (e.symm.trans (congrArg p.id u)),m⟩,e⟩
  · intro y m
    have g : p.node y ≠ p.node x := fun c =>
      d.distinct m ((b.table _ (d.part m)).symm.trans ((congrArg s.table c).trans (b.table _ d.mem)))
    change patch s.table (s.slot (p.id x)) 0 (p.node y) = p.id y
    rw [l,patch,ite_eq_right g,b.table _ (d.part m)]
  · intro a h
    change patch s.table (s.slot (p.id x)) 0 a ≠ 0 at h
    rw [l] at h
    have q : a ≠ p.node x := fun e => h (ite_eq_left e)
    rw [patch,ite_eq_right q] at h
    obtain ⟨y,m,e⟩ := b.found _ h
    exact ⟨y,d.remains.mpr ⟨fun u => q (e.symm.trans (congrArg p.node u)),m⟩,e⟩
  · intro i
    change s.refs i-(s.slot (p.id x)).out i = (p.drop x).refs i + hit s.root i
    rw [l,b.counted,Names.refs_eq d.mem];omega
  · intro i h g
    change patch s.slot (p.id x) blank i ≠ blank at h
    have q : i ≠ p.id x := fun u => h (ite_eq_left u)
    rw [patch,ite_eq_right q] at h
    change s.refs i-(s.slot (p.id x)).out i = 0 at g
    simp only [Store.release,List.mem_cons]
    by_cases a : (s.slot (p.id x)).l = i
    · exact .inl a.symm
    by_cases c : (s.slot (p.id x)).r = i
    · exact .inr (.inl c.symm)
    rw [Frame.out,hit_ne a,hit_ne c,Nat.add_zero,Nat.sub_zero] at g
    have t := b.queued _ h g
    rw [d.stack,List.mem_cons] at t
    exact .inr (.inr (t.resolve_left q))
  · intro i m
    have q := b.child (b.busy d.mem)
    simp only [Store.release,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact q.1
    · exact q.2
    exact b.tasks _ (d.stack.symm ▸ List.mem_cons_of_mem _ m)

theorem decrease : load (s.release (p.id x) ds) (p.drop x) + 1 = load s p := by
  simp only [load,Store.release,d.stack,List.length_cons,d.length]
  omega

end Dead
end Planar.SCPU.Heap
