module

public import Diameter.DistinctIncidences

@[expose] public section

/-!
# Per-goal costs with shared incidence lists

Each goal specifies a number and a short list of initial bids. The
initial bids may include several copies of the same component number.
Only references to the common cliques are copied between inputs.
-/

namespace Diameter.Search.SeedArray

open Engine Meter

structure Request where
  id : Nat
  start : List Bid
  deriving Inhabited

def build (a : Array Block) (n : Nat) (high : Int) (jobs : Jobs) (q : Request) :
    Meter Memo.Input :=
  let s := reduce high q.start
  let b := tabulate n (fun i =>
    (s.out.key i).next (fun t => unit [Arc.mk n i (t.getD high)]))
  ⟨⟨q.id,a++b.out,jobs⟩,s.work+b.work+2+a.size+n⟩

def buildAll (a : Array Block) (n : Nat) (high : Int) (jobs : Jobs)
    (xs : List Request) : Meter (List Memo.Input) :=
  let r := array xs (build a n high jobs)
  ⟨r.out.toList,r.work+1+xs.length⟩

variable {n h k m R L : Nat} {a : Array Block} {high : Int} {jobs : Jobs}
  {q : Request} {xs : List Request}

@[simp] theorem blocks (a : Array Block) (n : Nat) (high : Int) (jobs : Jobs) (q : Request) :
    (build a n high jobs q).out.blocks = extend a n (value high q.start) := by
  simp [build,tabulate,array,extend,value,Function.comp_def,unit]
  rfl

@[simp] theorem makeList (a : Array Block) (n : Nat) (high : Int) (jobs : Jobs)
    (xs : List Request) :
    (buildAll a n high jobs xs).out = xs.map (fun x => (build a n high jobs x).out) := by
  simp [buildAll,array,Function.comp_def]

def singleFee (n h b L : Nat) :=
  4+(2*h+5)*L+(h+6)*n+b+n

theorem build_work (room : n < 2^h) (proper : ∀ x ∈ q.start, x.dst < n)
    (short : q.start.length ≤ L) (a : Array Block) (high : Int) (jobs : Jobs) :
    (build a n high jobs q).work ≤ singleFee n h a.size L := by
  have r := reduce_work (xs:=q.start) h high (fun _ m => Nat.lt_trans (proper _ m) room)
  have len := Nat.mul_le_mul_left (2*h+5) short
  have scan := tabulate_work (n:=n) (d:=h+3) (g:=fun i =>
    ((reduce high q.start).out.key i).next (fun t => unit [Arc.mk n i (t.getD high)])) (by
      intro i hi
      have := (reduce high q.start).out.key_cost (Nat.lt_trans hi room)
      simp only [next_work,unit]; omega)
  rw [show h+3+3=h+6 by omega] at scan
  dsimp only [build,singleFee]
  omega

def buildFee (n h b L z : Nat) := 2+(singleFee n h b L+4)*z

theorem all_work (room : n < 2^h)
    (proper : ∀ q ∈ xs, ∀ x ∈ q.start, x.dst < n)
    (short : ∀ q ∈ xs, q.start.length ≤ L) (a : Array Block) (high : Int) (jobs : Jobs) :
    (buildAll a n high jobs xs).work ≤ buildFee n h a.size L xs.length := by
  have := array_work (xs:=xs)
    (fun q m => build_work room (proper q m) (short q m) a high jobs)
  simp only [buildAll,buildFee,Nat.add_mul] at this ⊢
  omega

variable {V I : Type} {G : Graph V} {H : I → Graph V} {z : Division G H}
  {Q : Diameter.Quotient z n} {δ : V → V → Int} {goal : Nat → V}

structure Common (Q : Diameter.Quotient z n) (a : Array Block) (k m R : Nat) : Prop where
  graph : relation (load a) = Q.fixed
  size : ∀ j, j < a.size → (load a j).length ≤ m
  ports : ∀ j, j < a.size → ∃ site, Memo.LocalPorts Q (load a j) k R site

theorem Common.sparse (good : Common Q a k m R) : Sparse a k := by
  intro j hj
  obtain ⟨site,t⟩ := good.ports _ hj
  refine ⟨(List.range k).map (fun i => Q.label (site i)),by simp,?_⟩
  intro v hv
  obtain ⟨i,hi,_,e⟩ := t.cover _ hv
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩

theorem Common.valid (good : Common Q a k m R) : Incidence.valid n a := by
  intro j e m
  have r : relation (load a) e.src e.dst e.cost := ⟨j,m⟩
  rw [good.graph] at r
  obtain ⟨x,y,p,f,t⟩ := r
  rw [f,t]
  exact ⟨Nat.le_of_lt (Q.range _ p.1),Nat.le_of_lt (Q.range _ p.2.1)⟩

theorem listed (good : Common Q a k m R) (index : Indexed (load (skeleton a n)) jobs h n)
    (dist : Realizes G δ) (pos : ∀ x y a, G x y a → 0 ≤ a)
    (bound : ∀ x y, δ x y < high) (seeds : ∀ q ∈ xs, Lists Q (goal q.id) q.start) :
    Memo.Listed Q a.size h m k R (load a) (buildAll a n high jobs xs).out
      (fun p => goal p.goal) δ := by
  rw [makeList]
  constructor
  · intro p m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    rw [blocks]
    exact indexed index _
  · intro p m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    rw [blocks]
    exact ⟨_,graph good.graph _,(seeds q mq).valid dist pos bound⟩
  · intro p m j hj
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    rw [blocks,front hj]
  · exact good.size
  · intro p m j _ hj
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    rw [blocks,back (Nat.le_of_not_gt hj)]
    split <;> simp [stem]
  · exact good.ports

end Diameter.Search.SeedArray
