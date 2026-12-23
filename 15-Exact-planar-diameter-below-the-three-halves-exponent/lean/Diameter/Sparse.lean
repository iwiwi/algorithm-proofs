module

public import Diameter.Unbias

@[expose] public section

namespace Diameter.Seeded

open Planar.QCircuit Cycles

variable {V : Type} {es : List (Edge V)} {s : Seed V} {n k : Nat} {d : V → Int}
  {e : Search.Arc} {I : Index V n}

def start (I : Index V n) (s : Seed V) (x : V) : Option Search.Arc :=
  (biased n s x).map fun a => ⟨n,code I x,a+1⟩

def travel (I : Index V n) (a : Edge V) : Search.Arc :=
  ⟨code I a.src,code I a.dst,a.cost*(n+1 : Nat)+1⟩

def flat (I : Index V n) (es : List (Edge V)) (s : Seed V) :=
  I.list.filterMap (start I s) ++ es.map (travel I)

def label (I : Index V n) (d : V → Int) (i : Nat) :=
  if h : i < n then d (I.val ⟨i,h⟩) + 1 else 0

theorem atV (I : Index V n) (d : V → Int) (x : V) :
    label I d (code I x) = d x + 1 := by simp [label,code,I.left]

theorem endV (I : Index V n) (d : V → Int) : label I d n = 0 := by simp [label]

theorem splits : e ∈ flat I es s ↔
    (∃ x a, biased n s x = some a ∧ e = ⟨n,code I x,a+1⟩) ∨
    (∃ b ∈ es, e = travel I b) := by
  simp [flat,List.mem_filterMap,start,I.all,Option.map_eq_some_iff]
  simp [eq_comm]

theorem size (I : Index V n) (es : List (Edge V)) (s : Seed V) :
    (flat I es s).length ≤ n+es.length := by
  rw [flat,List.length_append,List.length_map]
  have := List.length_filterMap_le (start I s) I.list
  rw [I.length] at this
  omega

theorem valid (I : Index V n) (p : Labels (scaled n (net es)) (biased n s) d) :
    Search.Flat.Exact (flat I es s) n (label I d) := by
  constructor
  · exact endV _ _
  · intro i hi
    rw [label,dite_eq_left hi]
    have := p.nonneg (I.val ⟨i,hi⟩)
    omega
  · intro e m
    rcases splits.mp m with ⟨x,a,_,rfl⟩|⟨b,_,rfl⟩
    · exact ⟨Nat.le_refl _,Nat.le_of_lt (I.key x).isLt⟩
    exact ⟨Nat.le_of_lt (I.key b.src).isLt,Nat.le_of_lt (I.key b.dst).isLt⟩
  · intro e m
    rcases splits.mp m with ⟨x,a,q,rfl⟩|⟨b,t,rfl⟩
    · have := p.start _ _ q
      dsimp only
      rw [atV,endV]; omega
    have := p.move b.src b.dst _ ⟨b.cost,t,rfl⟩
    simp only [travel,atV]
    omega
  intro i hi
  let x := I.val ⟨i,hi⟩
  have eq : code I x = i := congrArg Fin.val (I.right ⟨i,hi⟩)
  rcases p.link x with hit|⟨y,_,⟨c,g,rfl⟩,l,w⟩
  · refine ⟨_,splits.mpr (.inl ⟨x,_,hit,rfl⟩),eq,?_,?_⟩
    · dsimp only
      rw [endV,←eq,atV]
      have := p.nonneg x
      omega
    dsimp only
    rw [endV,←eq,atV,Int.zero_add]
  refine ⟨_,splits.mpr (.inr ⟨⟨y,x,c⟩,g,rfl⟩),eq,?_,?_⟩ <;>
    simp only [travel,←eq,atV] <;> omega

def run (I : Index V n) (es : List (Edge V)) (s : Seed V) (k : Nat) : Meter (Array Int) :=
  let t := Search.Flat.solve (flat I es s) n k
  let u := Multiple.writeLabels t.out
  let arr := Meter.array I.list (fun x => (u.out.key (code I x)).next
    (fun v => Meter.unit (decode n (v-1))) 2)
  arr.add (4*n+3*es.length+4+t.work+u.work)

def read (I : Index V n) (a : Array Int) (x : V) := (Meter.read a (code I x)).out

def fee (n b k : Nat) := (50*k+220)*(n+b+1)

theorem solve (I : Index V n) (p : Ready (net es) s) (cap : n+es.length < 2^k) :
    let z := run I es s k
    (∀ x, Best (net es) s x (read I z.out x)) ∧ z.work ≤ fee n es.length k := by
  have ex := (p.stretch n).best
  let d := fun x => (ex x).choose
  have b : Labels (scaled n (net es)) (biased n s) d :=
    (p.stretch n).labels (p.positive n) (fun x => (ex x).choose_spec)
  have small := size I es s
  let t := Search.Flat.solve (flat I es s) n k
  let u := Multiple.writeLabels t.out
  obtain ⟨perm,ok,w⟩ := Search.Flat.solve_spec (valid I b) (h:=k) (by omega) (by omega)
  have codeLt (x : V) : code I x < n := (I.key x).isLt
  have hit (x : V) : (u.out.key (code I x)).out = d x+1 := by
    have z := Multiple.labels_value ok (perm.mem_iff.mpr
      (List.mem_range.mpr (Nat.lt_succ_of_lt (codeLt x))))
    rw [atV] at z
    exact z
  constructor
  · intro x
    have eq : read I (run I es s k).out x = decode n (d x) := by
      simp only [read,run,Meter.add_out,Meter.array,Meter.read,List.getElem?_toArray,
        List.getElem?_map,Index.list,code,List.getElem?_ofFn,(I.key x).isLt,↓reduceDIte,
        Fin.eta,I.left,Option.map_some,Option.getD_some,Meter.next_out,Meter.unit]
      change decode n ((u.out.key (code I x)).out-1) = _
      rw [hit,Int.add_sub_cancel]
    rw [eq]
    exact unbias I b x
  have ct := perm.length_eq
  rw [List.length_map,List.length_range] at ct
  have yr := Multiple.labels_cost (bs:=t.out) (n:=n) (k:=k) (by omega) (by
    intro a m
    exact Nat.le_of_lt_succ (List.mem_range.mp (perm.subset (List.mem_map.mpr ⟨a,m,rfl⟩))))
  have arr := Meter.array_work (xs:=I.list) (d:=k+4) (f:=fun x =>
    (u.out.key (code I x)).next (fun v => Meter.unit (decode n (v-1))) 2) (by
      intro x _
      have := u.out.key_cost (h:=k) (i:=code I x) (by have := codeLt x; omega)
      simp only [Meter.next_work,Meter.unit]; omega)
  rw [I.length] at arr
  have same : t.out.length = n+1 := ct
  rw [same] at yr
  have z := Nat.mul_le_mul_left k small
  simp only [run,Meter.add_work,fee,u,t,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at w yr arr z ⊢
  rw [Nat.mul_comm n k] at yr
  omega

end Diameter.Seeded
