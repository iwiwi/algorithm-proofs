module

public import Diameter.Cycles
public import Diameter.Tables

@[expose] public section

namespace Diameter.Cycles

open Planar.QCircuit Planar.QFace Planar.Credit Climb PathOrder
open scoped Classical

variable {D V : Type} {a : D → V} {f : D → D} {h n k : Nat}
  {I : Index D h} {J : Index V n} {K : D → Nat} {H : V → Nat}
  {xs : List D} {x : V}

def first [Inhabited D] (H : V → Nat) (a : D → V) : List D → Meter (Trie D)
  | [] => ⟨.empty,1⟩
  | d::ds => (first H a ds).next (fun T => T.put (H (a d)) d)

theorem first_cost [Inhabited D] (key : Keys H k) (a : D → V) (xs : List D) :
    (first H a xs).work ≤ 1+xs.length*(k+2) := by
  induction xs with
  | nil => simp [first]
  | cons d xs ih =>
    have := (first H a xs).out.put_cost d (key.size (a d))
    rw [first,Meter.next_work,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem first_spec [Inhabited D] (key : Keys H k) (d : D) (m : d ∈ xs) :
    a (((first H a xs).out.key (H (a d))).out) = a d := by
  induction xs with
  | nil => contradiction
  | cons e ds ih =>
    rw [first,Meter.next_out,Trie.key_put]
    split
    next eq => exact (key.one _ _ eq).symm
    next diff =>
      exact ih ((List.mem_cons.mp m).resolve_left (fun eq => diff (by rw [eq])))

theorem first_all [Inhabited D] (key : Keys H k) (o : Orbits f a) (I : Index D h)
    (x : V) : a (((first H a I.list).out.key (H x)).out) = x := by
  obtain ⟨d,rfl⟩ := o.full x
  exact first_spec key d (I.all _)

def fiber (a : D → V) (x : V) (d : D) := x = a d

theorem total_fibers (I : Index D h) (J : Index V n) (a : D → V) :
    total (fun x => I.count (fiber a x)) J.list = h := by
  unfold Index.count Index.mass fiber
  rw [total_swap]
  have one (d : D) (_ : d ∈ I.list) :
      total (fun x => if x = a d then 1 else 0) J.list = 1 := J.single _
  rw [total_congr _ _ _ one,total_const,I.length,Nat.one_mul]

variable [Inhabited D] [DecidableEq D]

def all (K : D → Nat) (H : V → Nat) (f : D → D) (h : Nat) (T : Trie D) :
    List V → Meter (Trie Nat)
  | [] => ⟨.empty,1⟩
  | x::xs =>
    let p := T.key (H x)
    let t := all K H f h T xs
    (scan K f p.out h p.out 0 t.out).add (p.work+t.work+2)

variable {B : Trie D}

omit [Inhabited D] in
theorem scan_one (I : Index D h) (o : Orbits f a) (key : Keys K k)
    (d : D) (x : V) (eq : a d = x) (T : Trie Nat) :
    let z := scan K f d h d 0 T
    (∀ e, (z.out.key (K e)).out =
      if x = a e then offset f d e else (T.key (K e)).out) ∧
    z.work ≤ I.count (fiber a x)*(k+4) := by
  have same : Remaining f a d 0 = fiber a x := by funext e; simp [Remaining,eq,fiber]
  obtain ⟨data,w⟩ := scan_spec I o key (g:=d) rfl (offset_start f d) (I.bound _) T
  rw [same] at w
  exact ⟨fun e => by simpa only [same,fiber] using data e,w⟩

theorem all_ok (I : Index D h) (o : Orbits f a) (key : Keys K k) (roots : Keys H k)
    (init : ∀ x, a ((B.key (H x)).out) = x) (vs : List V) :
    let z := all K H f h B vs
    (∀ d, a d ∈ vs → (z.out.key (K d)).out = offset f (B.key (H (a d))).out d) ∧
    z.work ≤ 1+vs.length*(k+3)+total (fun x => I.count (fiber a x)) vs*(k+4) := by
  induction vs with
  | nil => simp [all,total]
  | cons x vs ih =>
    obtain ⟨value,price⟩ := ih
    obtain ⟨step,w⟩ := scan_one I o key _ _ (init x) (all K H f h B vs).out
    have := B.key_cost (roots.size x)
    rw [all]
    constructor
    · intro d m
      rw [Meter.add_out,step]
      split
      next eq => rw [eq]
      next diff => exact value d ((List.mem_cons.mp m).resolve_left (Ne.symm diff))
    rw [Meter.add_work,List.length_cons,Nat.succ_mul vs.length,total,Nat.add_mul]
    omega

def code (I : Index D h) (d : D) := (I.key d).val

omit [Inhabited D] [DecidableEq D] in
theorem codes (I : Index D h) (cap : h ≤ 2^k) : Keys (code I) k :=
  ⟨fun d => Nat.lt_of_lt_of_le (I.key d).isLt cap,fun _ _ e => I.inj (Fin.ext e)⟩

def positions (I : Index D h) (J : Index V n) (a : D → V) (f : D → D) :
    Meter (Array Nat) :=
  let T := first (code J) a I.list
  let x := all (code I) (code J) f h T.out J.list
  let tab := Meter.array I.list (fun d => x.out.key (code I d))
  tab.add (T.work+x.work+n+h+2)

def order (I : Index D h) (table : Array Nat) (d : D) :=
  (Meter.read table (code I d)).out

theorem positions_spec (I : Index D h) (J : Index V n) (o : Orbits f a)
    (room : h ≤ 2^k) (size : n ≤ 2^k) :
    let tab := positions I J a f
    (∀ x, ∃ g, a g = x ∧ ∀ d, a d = x → order I tab.out d = offset f g d) ∧
    tab.work ≤ (3*k+14)*h + (k+4)*n + 5 := by
  let T := (first (code J) a I.list).out
  let X := all (code I) (code J) f h T J.list
  have init (x : V) : a ((T.key (code J x)).out) = x := first_all (codes J size) o I x
  obtain ⟨hit,price⟩ := all_ok I o (codes I room) (codes J size) init J.list
  have lift := first_cost (codes J size) a I.list
  have tab := Meter.array_work (xs:=I.list) (f:=fun d => X.out.key (code I d))
    (d:=k+1) (fun d _ => X.out.key_cost ((codes I room).size d))
  rw [total_fibers,J.length] at price
  rw [I.length] at lift tab
  constructor
  · intro x
    refine ⟨_,init x,?_⟩
    intro d eq
    have curr := hit d (J.all _)
    rw [eq] at curr
    change (Meter.read (Meter.array I.list (fun d => X.out.key (code I d))).out
      (code I d)).out = _
    rw [←curr]
    simp [Meter.read,Meter.array,Index.list,code,I.left,X]
  simp only [positions,Meter.add_work]
  simp only [X,T,Nat.add_mul,Nat.mul_assoc] at lift price tab ⊢
  rw [Nat.mul_add,Nat.mul_comm h k] at lift
  rw [Nat.mul_add n,Nat.mul_add h,Nat.mul_comm h k,Nat.mul_comm n k] at price
  omega

end Diameter.Cycles
