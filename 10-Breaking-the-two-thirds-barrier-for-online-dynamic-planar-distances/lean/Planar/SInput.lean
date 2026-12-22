module
public import Planar.SInstall
public import Planar.QRoot

@[expose] public section

namespace Planar.SCPU
open Target QAugment QArtificial Cell

/-- Fixed topology, including the auxiliary ribbons on the input tape. -/
structure Problem (density degree : Nat) where
  n : Nat
  m : Nat
  k : Nat
  two : 2 ≤ n
  sparse : m ≤ density*n
  few : k ≤ n
  g : Map n m k
  ok : spherical g

variable {D E : Nat}
namespace Problem
variable (a : Problem D E)

abbrev r := a.m+a.k
def W := a.n^E
def fee := (QRoot.H a.m a.k + a.n + 1)*a.W+1
def legal (w : Weights a.m) := ∀ e, w e ≤ a.W

theorem large : a.W ≤ a.fee := by
  unfold fee
  rw [Nat.succ_mul]
  omega
theorem big : a.n*a.W < a.fee :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
theorem enough : QRoot.H a.m a.k * a.W < a.fee :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))

def ribbonPrice (w : Weights a.m) (d : Fin a.r) :=
  if h : d.val < a.m then w ⟨d.val,h⟩ else 0

def len := 3+5*a.r
def field (e : Fin a.r) (t : Nat) := 3+5*e.val+t

theorem within (e : Fin a.r) {t} (l : t < 5) : a.field e t < a.len := by
  unfold field len;omega

theorem data (w : Weights a.m) (e : Fin a.r) (t : Nat) (l : t < 5) :
    input a.g w (a.field e t) =
    match t with
    | 0 => (a.g.atV (e,false)).val
    | 1 => (a.g.atV (e,true)).val
    | 2 => code (a.g.rot (e,false))
    | 3 => code (a.g.rot (e,true))
    | _ => a.ribbonPrice w e := by
  have eq : (a.field e t-3)/5 = e.val := by unfold field;omega
  have r : (a.field e t-3)%5 = t := by unfold field;omega
  have h : 3 ≤ a.field e t := by unfold field;omega
  unfold input
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [eq,r,dite_eq_left e.isLt,Fin.eta]
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl

theorem start (w : Weights a.m) :
    tape a.g w = pair (nat a.n) (pair (nat a.m) (pair (nat a.k)
      (seq (fun j => nat (input a.g w (j+1+1+1))) (List.range (5*a.r))))) := by
  unfold tape
  rw [Nat.add_comm 3, List.range_succ_eq_map,cons,seq_map,
    List.range_succ_eq_map,cons,seq_map,List.range_succ_eq_map,cons,seq_map]
  rfl

theorem bound_code (d : Dart a.r) : code d ≤ 2*a.r := by
  rcases d with ⟨x,b⟩
  cases b <;> simp [code] <;> omega

end Problem

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {a : I → Problem D E} {w : ∀ i, Weights (a i).m}

structure Given (G : Ctx I) (a : I → Problem D E) (w : ∀ i, Weights (a i).m) : Prop where
  n : G.Idx (fun i => (a i).n)
  m : G.Idx (fun i => (a i).m)
  k : G.Idx (fun i => (a i).k)
  small : G.Small (fun i => (a i).n)
  valid : ∀ i, (a i).legal (w i)
  array : G.Vec (fun i j => nat (input (a i).g (w i) j)) (fun i => List.range (a i).len)

theorem Given.pull (g : G.Given a w) (h : Access G H f) :
    H.Given (fun j => a (f j)) (fun j => w (f j)) :=
  ⟨g.n.pull h,g.m.pull h,g.k.pull h,g.small.pull h,fun _ => g.valid _,g.array.pull h⟩

theorem given (s : G.Small (fun i => (a i).n)) (v : ∀ i, (a i).legal (w i))
    (r : G.Fast (fun i => tape (a i).g (w i))) : G.Given a w := by
  have u := r.same (fun i => (a i).start (w i))
  have m := ((Small.const G D).mul s).le (fun i => (a i).sparse)
  have k := s.le (fun i => (a i).few)
  have l := ((Small.const G 3).add ((Small.const G 5).mul (m.add k))).le
    (t:=fun i => (List.range (a i).len).length) (by simp [Problem.len])
  exact ⟨⟨u.left,s.count⟩,⟨u.right.left,m.count⟩,⟨u.right.right.left,k.count⟩,
    s,v,⟨(pack (A:=fun _ => Nat) (L:=fun i => List.range (a i).len)
    (code:=fun i j => nat (input (a i).g (w i) j)) r l.count).quick l,l.count⟩⟩

theorem Given.r (g : G.Given a w) : G.Idx (fun i => (a i).r) := g.m.add g.k
theorem Given.few (g : G.Given a w) : G.Small (fun i => (a i).r) :=
  ((((Small.const G D).mul g.small).le (fun i => (a i).sparse))).add
    (g.small.le (fun i => (a i).few))
theorem Given.W (g : G.Given a w) : G.Idx (fun i => (a i).W) := g.n.pow E
theorem Given.h (g : G.Given a w) : G.Idx (fun i => QRoot.H (a i).m (a i).k) :=
  (Idx.const _ 54).mul g.r
theorem Given.fee (g : G.Given a w) : G.Idx (fun i => (a i).fee) :=
  ((g.h.add g.n).increment.mul g.W).increment

theorem Given.data (g : G.Given a w) {e : ∀ i, Fin (a i).r} (l : G.Idx (fun i => (e i).val))
    (t : Nat) (u : t < 5) :
    G.Fast (fun i => nat (input (a i).g (w i) ((a i).field (e i) t))) := by
  have j := ((Idx.const G 3).add ((Idx.const _ 5).mul l)).add (Idx.const _ t)
  exact g.array.get j (x:=fun i => (a i).field (e i) t) (by
    intro i; rw [List.getElem?_eq_getElem (by rw [List.length_range];exact (a i).within (e i) u)]
    rw [List.getElem_range];rfl)

end Ctx
end Planar.SCPU
