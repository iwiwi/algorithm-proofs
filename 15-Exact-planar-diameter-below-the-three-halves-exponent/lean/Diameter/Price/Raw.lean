module

public import Diameter.Price.Bellman
public import Diameter.FiniteRange

@[expose] public section

/-!
# Direct feasible prices and restoration of a distance
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

open Seeded

variable {V D : Type} {es : List (Edge X)} {vs : List X} {t : Nat}

def raw (I : Index X n) (es : List (Edge X)) (p : Table) :=
  batch es fun e =>
    let v := atVertex I p e.dst
    ⟨(e.src,e.cost+v.out),v.work+3⟩

theorem raw_spec (I : Index X n) (es : List (Edge X)) :
    OffersFor I (net es) (raw I es) := by
  intro p x z
  rw [Found]
  simp only [raw,batch_mem,price,net]
  constructor
  · rintro ⟨a,⟨⟨u,v,c⟩,m,e⟩,l⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,m,l⟩
  exact fun ⟨y,c,m,l⟩ => ⟨_,⟨_,m,rfl⟩,l⟩

def plain (I : Index X n) (es : List (Edge X)) (t : Nat) : Meter Table :=
  loop I (raw I es) t

def plainFee (k t h : Nat) := loopFee k t (1+(2+(k+1+3))*h+h)

theorem plain_spec (I : Index X n) (cap : n ≤ 2^k) (safe : Safe (net es))
    (cover : Covers (net es) vs) (long : vs.length ≤ t) :
    let q := plain I es t
    Feasible (net es) (price I q.out) ∧ q.work ≤ plainFee k t es.length := by
  refine ⟨correct (raw_spec I es) safe cover (Nat.le_succ_of_le long),charged cap I _ t ?_⟩
  intro s
  unfold volume raw
  rw [batch_length]
  exact Nat.add_le_add_right (batch_cost (fun x _ => Nat.add_le_add_right (read_fee cap ..) _)) _

theorem admits (I : Index X n) (safe : Safe (net es)) :
    ∃ p, Feasible (net es) p :=
  ⟨_,correct (raw_spec I es) safe (xs:=I.list) (fun _ _ _ _ => ⟨I.all _,I.all _⟩)
    (t:=n) (by rw [I.length];omega)⟩

def shift (H : Graph X) (p : X → Int) : Graph X :=
  fun x y a => ∃ c, H x y c ∧ a = c+p y-p x

theorem shifted (p : X → Int) (w : Walk H x y c) :
    Walk (shift H p) x y (c+p y-p x) := by
  induction w with
  | nil x => rw [show (0:Int)+p x-p x = 0 by omega];exact .nil _
  | @step x u y a b e _ ih =>
    rw [show a+b+p y-p x = (a+p u-p x)+(b+p y-p u) by omega]
    exact .step ⟨_,e,rfl⟩ ih

theorem unshifted {p : X → Int} (w : Walk (shift H p) x y c) :
    Walk H x y (c+p x-p y) := by
  induction w with
  | nil x => rw [show (0:Int)+p x-p x = 0 by omega];exact .nil _
  | @step x u y a b e _ ih =>
    obtain ⟨t,e,rfl⟩ := e
    rw [show t+p u-p x+b+p x-p y = t+(b+p u-p y) by omega]
    exact .step e ih

theorem unprice {p : X → Int} (m : Shortest (shift H p) x y c) :
    Shortest H x y (c+p x-p y) := by
  refine ⟨unshifted m.1,fun d w => ?_⟩
  have := m.2 _ (shifted p w)
  omega

theorem Feasible.nonnegative {p : X → Int} (h : Feasible H p) :
    ∀ x y c, shift H p x y c → 0 ≤ c := by
  rintro x y c ⟨a,e,rfl⟩
  have := h _ _ _ e
  omega

theorem Feasible.normalized {M : Nat} {p : X → Int} (h : Feasible H p) (I : Index X n)
    (full : Reaches H) (cap : ∀ x y c, H x y c → c ≤ (M : Int)) (a b : X) :
    (p a-p b).natAbs ≤ n*M := by
  have one (x y : X) : p x-p y ≤ (n*M : Nat) := by
    obtain ⟨_,w⟩ := full x y
    obtain ⟨c,q,j⟩ := w.bounded I cap
    have := h.walk q
    omega
  have := one a b
  have := one b a
  omega

end Diameter.Price
