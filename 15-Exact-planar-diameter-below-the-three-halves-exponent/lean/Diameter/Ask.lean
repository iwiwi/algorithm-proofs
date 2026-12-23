module

public import Diameter.Install

@[expose] public section

/-!
# A threshold query against all blocks of one hole
-/

namespace Diameter.Cuts.Frame.Scene

open Planar.QCircuit Planar.Credit Names Meter Growth

variable {X U : Type} {b m n N l L R Y s A : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l) (r : Fin m → Inputs.Search U)
  (h : Fin m → List (Item m n)) (u : U) (Z : Int) (i : Fin m)

def ask : Meter Bool :=
  let y := ordered c d i (h i)
  let qs := e.a.cuts.list i e.a.fine u y.out
  (r i u Z qs).add (y.work+8+24*y.out.length)

def query (g : Children m n) (es : Pairs) (Z : Int) : Meter Bool :=
  let t := board g es
  let y := batch (Index.fin m).list (e.ask r t.out u Z)
  ⟨y.out.any id,t.work+y.work+3*m+4⟩

def ExistsFar (f : X → Fin b → Int) (w : U → Fin b → Int) (u : U) (Z : Int) :=
  ∃ x, ∀ j, Z ≤ (e.a.bonus.atLabel (e.a.want u)).value x (w u j + f x j)

def askCost (k group len : Nat) := Growth.base k^62*(1+group+len)

theorem askBound {k j q : Nat} (room : j < 2^k) :
    2 + (5+Sort.rate j*j+8+24*j +
      (Growth.base k^52*(1+1+j) + Growth.base k^52*(1+q+j)+3)) ≤ askCost k q j := by
  have sz := logs room
  have pos : 0 < 1+q+j := by omega
  have a : q ≤ 1+q+j := by omega
  have d : j ≤ 1+q+j := by omega
  have bl : Scalar k (Growth.base k^52) 52 := Nat.le_refl _
  unfold Sort.rate Sort.budget askCost
  apply Growth.expand
  · linear_count
  decide

variable {e r h} {es : Pairs} {g : Children m n}
  (ok : ∀ i, e.Solves i f w (r i))
  (room : e.scale.steps*(4*m) < 2^e.a.k)
  (small : es.length ≤ 2*m) (neigh : Neighbors e.a.cuts es h e.scale.steps)
  (cells : ∀ x, SparseCells c es (fun j => w u j + f x j))

theorem enough (t : Nat) (le : es.length ≤ 2*m) : t*(2*es.length) ≤ t*(4*m) :=
  Nat.mul_le_mul_left _ (by omega)

include ok room small cells

theorem ask_spec [Inhabited X] (neigh : Neighbors e.a.cuts es h e.scale.steps) (i : Fin m) :
    let q := e.ask r h u Z i
    (q.out = true ↔ Hit c i e.I.list f (w u) (e.a.bonus.atLabel (e.a.want u)) es Z) ∧
      2+q.work ≤ askCost e.a.k e.groups (h i).length := by
  obtain ⟨sorted,le,work⟩ := order_spec neigh i
  obtain ⟨res,fee⟩ := ok i u Z es _ sorted ((cells default).simple i)
  have len := Nat.lt_of_le_of_lt (Nat.le_trans
    (dominates (fun i => (h i).length) ((Index.fin m).all i))
    (Nat.le_trans neigh.count (enough _ small))) room
  refine ⟨res,Nat.le_trans ?_ (askBound (q:=e.groups) len)⟩
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right work _) (Nat.mul_le_mul_left _ le))
    (Nat.le_trans fee (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))) _))) _

def trialCost (k t group m : Nat) :=
  boardCost m t k (2*m) +
    (1+Growth.base k^62*((1+group)*m+t*(4*m)))+3*m+4

omit ok room cells in
theorem chargeBoard (k t : Nat) : boardCost m t k es.length ≤ boardCost m t k (2*m) := by
  have s := Nat.mul_le_mul_left 2 small
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ s) _)
      (Nat.mul_le_mul_left _ small)) _) (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)) _) _) _)

omit ok room small cells in
theorem by_cell (F : Fin b → Int) (z : SparseCells c es F)
    (a : Reward X) (x : X) (T : Int) :
    (∀ j, T ≤ a.value x (F j)) ↔
    ∃ i v, BestIn c i F v ∧ T ≤ a.value x v ∧ NeighborTests c es F i v := by
  constructor
  · intro h
    obtain ⟨i,v,u,t⟩ := z.accepts
    obtain ⟨j,_,rfl⟩ := u.1
    exact ⟨i,_,u,h j,t⟩
  rintro ⟨i,v,u,h,t⟩ j
  exact Int.le_trans h (a.nondec x (z.sound i v u t j))

theorem query_spec [Inhabited X] (cover : Grouping e.a.cuts g e.scale.steps)
    (cap : m ≤ 2^e.a.k) :
    let q := e.query r u g es Z
    (q.out = true ↔ e.ExistsFar f w u Z) ∧
      q.work ≤ trialCost e.a.k e.scale.steps e.groups m := by
  obtain ⟨t,v⟩ := board_spec cover cap es
  have point := ask_spec u Z ok room small cells t
  constructor
  · simp only [query,List.any_eq_true,batch_mem,id_eq]
    constructor
    · rintro ⟨_,⟨i,_,rfl⟩,yes⟩
      obtain ⟨x,_,h,parts⟩ := (point i).1.mp yes
      exact ⟨x,(by_cell _ (cells x) (e.a.bonus.atLabel (e.a.want u)) x Z).mpr ⟨i,h,parts⟩⟩
    rintro ⟨x,h⟩
    obtain ⟨i,v,f⟩ := (by_cell _ (cells x) (e.a.bonus.atLabel (e.a.want u)) x Z).mp h
    exact ⟨_,⟨i,(Index.fin m).all i,rfl⟩,(point i).1.mpr ⟨x,e.I.all x,v,f⟩⟩
  have y := total_le (Index.fin m).list _ _ fun i _ => (point i).2
  unfold askCost at y
  rw [total_scale,total_add _ (fun _ => 1+e.groups),total_const,Index.length] at y
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.le_trans v (chargeBoard small _ _))
    (Nat.add_le_add_left (Nat.le_trans y (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_trans t.count (enough _ small)) _))) _)) _) _

end Diameter.Cuts.Frame.Scene
