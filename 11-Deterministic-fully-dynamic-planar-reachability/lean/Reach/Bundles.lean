module
public import Reach.Price

@[expose] public section

/-! Output representation for a single cyclic list. A block has an
increasing list of targets. Each source either has no entry, or has a
single interval of offsets after cutting the order at the pivot. -/
namespace Reach.Same
open Gap Prune Publish

structure Block where
  cells : List Nat
  pole : Nat
  row : Nat → Range

abbrev Table := List Block
def serves (n : Nat) (b : Block) (x y : Nat) :=
  y ∈ b.cells ∧ contains (b.row x) (offset n b.pole y) = true
def covers (n : Nat) (t : Table) (x y : Nat) :=
  ∃ b, b ∈ t ∧ serves n b x y
def volume (t : Table) := (t.map (fun b => b.cells.length)).sum
def count (t : Table) (x : Nat) := t.countP (fun b => (b.row x).isSome)

structure Quality (n : Nat) (v : List Nat) (b : Block) : Prop where
  ordered : Ordered n b.cells
  inList : b.cells ⊆ v
  source : ∀ x, (b.row x).isSome = true → x ∈ v

variable {V : Type} {n p x y : Nat} {H : Rel V} {pos : Nat → V} {v : List Nat}

structure Represents (n : Nat) (H : Rel V) (pos : Nat → V) (v : List Nat) (t : Table) : Prop where
  good : ∀ b, b ∈ t → Quality n v b
  cells : volume t ≤ 2*v.length
  sparse : ∀ x, count t x ≤ rows v.length
  pairs : ∀ x y, covers n t x y ↔ x ∈ v ∧ y ∈ v ∧ Path H (pos x) (pos y)

theorem zero_outside {t : Table} (r : Represents n H pos v t) (a : x ∉ v) :
    count t x = 0 := List.countP_eq_zero.mpr (fun b m h => a ((r.good b m).source _ h))

theorem Quality.extend {b : Block} {w : List Nat} (h : Quality n w b) (sub : w ⊆ v) :
    Quality n v b :=
  ⟨h.ordered,fun _ m => sub (h.inList m),fun _ m => sub (h.source _ m)⟩

theorem covers_append (n : Nat) (t w : Table) (x y : Nat) :
    covers n (t++w) x y ↔ covers n t x y ∨ covers n w x y := by
  simp only [covers,List.mem_append,or_and_right,exists_or]

theorem volume_append (t w : Table) : volume (t++w) = volume t + volume w := by
  induction t with
  | nil => simp [volume]
  | cons b t ih =>
    simp only [volume,List.map_cons,List.sum_cons,List.cons_append] at ih ⊢
    omega

theorem count_append (t w : Table) (x : Nat) : count (t++w) x = count t x + count w x :=
  List.countP_append

theorem range_exists (D : Row) (bounded : ∀ i, D i → i < n) : ∃ r, Bounds D r := by
  by_cases empty : ∀ i, ¬D i
  · exact ⟨none,empty⟩
  obtain ⟨i,a⟩ := Classical.not_forall.mp empty
  have h : D i := Classical.byContradiction a
  obtain ⟨l,lo,minimum⟩ := min_witness D i h
  let Q := fun j => ∃ k, j = n-k ∧ D k
  obtain ⟨m,⟨r,rfl,hi⟩,maximum⟩ := min_witness Q (n-i) ⟨i,rfl,h⟩
  refine ⟨some (l,r),lo,hi,?_⟩
  intro j hj
  have u : n-r ≤ n-j := maximum _ ⟨j,rfl,hj⟩
  have jn := bounded j hj
  have rn := bounded r hi
  exact ⟨minimum j hj,by omega⟩

def seen (H : Rel V) (pos : Nat → V) (n p : Nat) (v : List Nat) (x i : Nat) :=
  x ∈ v ∧ ∃ y, y ∈ v ∧ Path H (pos p) (pos y) ∧ Path H (pos x) (pos y) ∧
    offset n p y = i

theorem seen_small (o : Ordered n v) (pm : p ∈ v) (i : Nat) (d : seen H pos n p v x i) :
    i < n := by
  obtain ⟨_,z,m,_,_,rfl⟩ := d
  have a := o.valid p pm
  have b := o.valid z m
  unfold offset
  split <;> omega

theorem span_iff (o : Ordered n v) (pm : p ∈ v)
    (h : Family (Real H pos n)) {r : Range} (k : Bounds (seen H pos n p v x) r)
    (ym : y ∈ v) (py : Path H (pos p) (pos y)) :
    contains r (offset n p y) = true ↔ x ∈ v ∧ Path H (pos x) (pos y) := by
  rw [contains_span k]
  refine ⟨?_,fun ⟨xm,xy⟩ => Extract.span_point ⟨xm,y,ym,py,xy,rfl⟩⟩
  rintro ⟨a,c,⟨xm,i,im,pi,xi,rfl⟩,⟨_,j,jm,pj,xj,rfl⟩,l,m⟩
  have pn := o.valid p pm
  have yn := o.valid y ym
  have first := o.valid _ im
  have last := o.valid _ jm
  have use := pivot_interval pn (h ⟨x,o.valid x xm⟩ ⟨p,pn⟩) y
  have k1 := use.mp ⟨⟨yn,py⟩,i,j,⟨first,pi⟩,⟨last,pj⟩,⟨first,xi⟩,⟨last,xj⟩,l,m⟩
  exact ⟨xm,k1.2.2⟩

def localPos (pos : Nat → V) (v : List Nat) (i : Nat) := pos (point v i)

theorem hereditary (h : Family (Real H pos n)) (o : Ordered n v) :
    Family (Real H (localPos pos v) v.length) := by
  have eq (i : Fin v.length) :
      Real H (localPos pos v) v.length i =
      (fun j => j < v.length ∧
        Real H pos n ⟨point v i,o.valid _ (point_mem i.isLt)⟩ (point v j)) := by
    funext j
    apply propext
    exact ⟨fun ⟨jl,p⟩ => ⟨jl,o.valid _ (point_mem jl),p⟩,fun ⟨jl,_,p⟩ => ⟨jl,p⟩⟩
  intro i j
  rw [eq,eq]
  exact Gap.restrict (h _ _) _ _ o.inc

def called (v : List Nat) (P : Row) (y : Nat) := ∃ i, i < v.length ∧ point v i = y ∧ P i

structure Printed (H : Rel V) (pos : Nat → V) (n : Nat) (v : List Nat) (P : Row)
    (b : Block) : Prop where
  quality : Quality n v b
  members : b.cells = pick v (called v P)
  report : ∀ x y, serves n b x y ↔
    x ∈ v ∧ y ∈ v ∧ Path H (pos x) (pos y) ∧ called v P y

theorem print_pivot {P : Row} (h : Family (Real H pos n)) (o : Ordered n v)
    (pv : Pivot (Real H (localPos pos v) v.length) P) :
    ∃ b, Printed H pos n v P b := by
  rcases pv with none | ⟨t,rfl⟩
  · have emp : pick v (called v P) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y m
      obtain ⟨_,i,_,_,d⟩ := (picked _ _).mp m
      exact none _ d
    refine ⟨⟨[],0,fun _ => Option.none⟩,
      ⟨⟨by simp,by simp⟩,by simp,by simp⟩,emp.symm,?_⟩
    intro x y
    exact iff_of_false (by simp [serves]) (fun ⟨_,_,_,i,_,_,p⟩ => none _ p)
  · let p := point v t
    have pm := point_mem t.isLt
    let U := called v (Real H (localPos pos v) v.length t)
    have eq (y : Nat) : U y ↔ y ∈ v ∧ Path H (pos p) (pos y) := by
      constructor
      · rintro ⟨i,l,rfl,_,r⟩
        exact ⟨point_mem l,r⟩
      · rintro ⟨m,r⟩
        obtain ⟨i,l,rfl⟩ := locate m
        exact ⟨i,l,rfl,l,r⟩
    have he (x : Nat) : ∃ r, Bounds (seen H pos n p v x) r :=
      range_exists _ (seen_small o pm)
    let f := fun x => Classical.choose (he x)
    have ok (x) : Bounds (seen H pos n p v x) (f x) := Classical.choose_spec (he x)
    refine ⟨⟨pick v U,p,f⟩,⟨o.pick _,fun _ e => ((picked _ _).mp e).1,?_⟩,rfl,?_⟩
    · intro x m
      change (f x).isSome = true at m
      have a := ok x
      cases e : f x with
      | none => simp [e] at m
      | some r => rw [e] at a; exact a.1.1
    · intro x y
      change y ∈ pick v U ∧ contains (f x) (offset n p y) = true ↔
        x ∈ v ∧ y ∈ v ∧ Path H (pos x) (pos y) ∧ U y
      rw [picked,eq]
      constructor
      · rintro ⟨⟨ym,_,py⟩,hit⟩
        obtain ⟨xm,r⟩ := (span_iff o pm h (ok x) ym py).mp hit
        exact ⟨xm,ym,r,ym,py⟩
      · rintro ⟨xm,ym,r,_,py⟩
        exact ⟨⟨ym,ym,py⟩,(span_iff o pm h (ok x) ym py).mpr ⟨xm,r⟩⟩

end Reach.Same
