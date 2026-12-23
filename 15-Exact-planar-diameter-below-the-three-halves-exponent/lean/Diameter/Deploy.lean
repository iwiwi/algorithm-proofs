module

public import Diameter.Mount

@[expose] public section

/-!
# Preparing both row lists of a single anchor

Global ranks in the two disjoint lists need not agree. Each list has
its own ordered sweep of the same questions.
-/

namespace Diameter.Cuts.Frame.Scene

open Planar.QCircuit Names Meter Growth

variable {X U : Type} {b m n N l L R Y s : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l) (i : Fin m)

def join (q r : Inputs.Search U) : Inputs.Search U := fun u z tests =>
  let a := q u z tests
  let b := r u z tests
  ⟨a.out || b.out,a.work+b.work+3⟩

def deploy [Inhabited X] : Meter (Inputs.Search U) :=
  let order := Sort.order (c.precedes i e.a.roots e.a.k) e.I.list
  let p := e.classify i
  let a := targets (order.out.filter fun x => !(p.out x))
  let b := targets (order.out.filter p.out)
  let s := e.a.layout i
  let g := e.gaps i
  let q := e.mount s.out a.out (direct c i a.out (e.rows i) (e.columns i))
  let r := e.mount s.out b.out (e.heavy i b.out g.out).build
  ⟨join q.out r.out,order.work+p.work+a.work+b.work+s.work+g.work+q.work+r.work+12*N+10⟩

def groups := e.scale.bands+e.scale.steps

def Solves (f : X → Fin b → Int) (w : U → Fin b → Int) (r : Inputs.Search U) :=
  ∀ u z es zs, Sorted e.a.cuts es i zs → ¬Adj es i.val i.val →
    let v := r u z (e.a.cuts.list i e.a.fine u zs)
    (v.out = true ↔ Hit c i e.I.list f (w u) (e.a.bonus.atLabel (e.a.want u)) es z) ∧
    v.work ≤ Growth.base e.a.k ^ 52 * (1+1+zs.length) +
      Growth.base e.a.k ^ 52 * (1+e.groups+zs.length)+3

variable {e i}

theorem unite {xs : List X} {test : X → Bool} {r t : Inputs.Search U} (perm : xs.Perm e.I.list)
    (p : e.a.Handles i f w (xs.filter fun x => !test x) r 1)
    (q : e.a.Handles i f w (xs.filter test) t e.groups) : e.Solves i f w (join r t) := by
  intro u z es zs ok ne
  obtain ⟨a,b⟩ := p u z es zs ok ne
  obtain ⟨d,h⟩ := q u z es zs ok ne
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add b h) _⟩
  simp only [join,Bool.or_eq_true,a,d,Hit,List.mem_filter]
  constructor
  · rintro (⟨x,⟨hx,_⟩,w⟩|⟨x,⟨hx,_⟩,w⟩) <;> exact ⟨x,perm.subset hx,w⟩
  rintro ⟨x,hx,v⟩
  cases eq : test x with
  | false => exact .inl ⟨x,⟨perm.symm.subset hx,by simp [eq]⟩,v⟩
  | true => exact .inr ⟨x,⟨perm.symm.subset hx,eq⟩,v⟩

def prep (k Y b N T P R slots light : Nat) :=
  2+Growth.base k^24*N +
  (N*(2*k+7)+1024 * Growth.base (k+Y)^4) +
  (2+2*N)+(2+2*N)+sharedCost b+(8+40*T) +
  mountCost k Y P R light+mountCost k Y P slots N+12*N+10

theorem cost_mono {k Y P R n m : Nat} (le : n ≤ m) : mountCost k Y P R n ≤ mountCost k Y P R m :=
  Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ le) _) _) _

variable [Inhabited X] (a : e.Legal B z f w L R Y s)
include a

theorem Legal.deployed (i : Fin m) :
    let light := (e.D+e.D)*(2*e.scale.extent+1) + affected e.I f e.D (c.absolute i)
    e.Solves i f w (e.deploy i).out ∧ (e.deploy i).work ≤
      prep e.a.k Y b N e.scale.macroWidth e.scale.names R e.scale.options light := by
  let perm := Sort.order (c.precedes i e.a.roots e.a.k) e.I.list
  let p := (e.classify i).out
  let left := perm.out.filter fun x => !p x
  let right := perm.out.filter p
  obtain ⟨order,o,_⟩ := c.sort_spec i a.data.st e.I.list
  have len : perm.out.length = N := order.length_eq.trans e.I.length
  have l : left.length ≤ N := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq len)
  have r : right.length ≤ N := Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq len)
  have t := light_bound (a.left.ok i) (a.range i) e.I e.D (a.limits i).1 _ order
  obtain ⟨q,x⟩ := a.whole (targets_spec i (o.filter (fun x => !p x))) l
  obtain ⟨u,y⟩ := a.monge (targets_spec i (o.filter p)) r
    (fun _ h => (List.mem_filter.mp h).2)
  refine ⟨unite (e:=e) order q u,?_⟩
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (Nat.le_trans y (cost_mono r))
  apply Nat.add_le_add _ (Nat.le_trans x (cost_mono t))
  apply Nat.add_le_add _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.len i)) _)
  apply Nat.add_le_add _ (e.a.cuts.shared_work i _ _ _)
  apply Nat.add_le_add _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ r) _)
  apply Nat.add_le_add _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)
  exact Nat.add_le_add (a.sortTime i) (a.classTime i)

end Diameter.Cuts.Frame.Scene
