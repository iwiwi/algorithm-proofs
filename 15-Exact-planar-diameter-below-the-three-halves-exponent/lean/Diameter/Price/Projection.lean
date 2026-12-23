module

public import Diameter.Price.ExtraArcs

@[expose] public section

/-!
# Reading original prices and counting the full padding cost
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int}

variable (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (lo : ∀ e, -(M : Int) ≤ w e) (hi : ∀ e, w e ≤ (M : Int)) (env : Original B k W n h)

include lo in
theorem low (e : Y) : 0 ≤ raiseBy w M e := by
  have := lo e
  unfold raiseBy; omega

include hi in
theorem high (e : Y) : raiseBy w M e ≤ (↑(2*M) : Int) := by
  have := hi e
  unfold raiseBy; omega

def addCorners :=
  Padded.make S ok d (low lo) (high hi) (env.pad S)

theorem pad_charge :
    let z := addCorners S ok d lo hi env
    MapSize B z.out.n z.out.h z.out.f ∧ Power B z.work (E+300) := by
  let z := addCorners S ok d lo hi env
  obtain ⟨u,v,x,c⟩ := Padded.spec S ok d (low lo) (high hi) (env.pad S)
  have pos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.darts.key d).isLt
  power_setup env.space.toBase
  have := env.darts
  have := env.darts.down (numbers S).2
  have := env.grid
  have := env.upper
  refine ⟨⟨?_⟩,?_⟩
  · apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u v) x) 1)
    closed_cost
  apply Power.down _ (Nat.le_trans c (Padded.linear pos (Nat.le_refl _) (numbers S).2))
  closed_cost

variable (p : Padded A (raiseBy w M) (2*M))
  (size : MapSize B p.n p.h p.f)

def pull {V : Type} {a : Nat} (I : Index X n) (J : Index V a)
    (lift : X → V) (s : Table) :=
  Slots.store I (fun x => atVertex J s (lift x))

theorem pull_cost {V : Type} {a : Nat} (I : Index X n) (J : Index V a)
    (lift : X → V) (s : Table) (cap : a ≤ 2^k) :
    (pull I J lift s).work ≤ 2+(k+1+4)*n :=
  Slots.cost I (fun _ => read_fee cap ..)

def restore :=
  let r := triangulation p.S p.tri p.ok p.d env.space size (transfer p.o M n)
  r.next (pull S.vertices p.S.vertices (fun x => (p.lift x).val))

include hi d in
theorem restore_spec (safe : Safe (network A w)) :
    let z := restore S env p size
    Feasible (network A w) (Slots.atKey S.vertices z.out) ∧
      Power B z.work (request 32+30) := by
  let r := triangulation p.S p.tri p.ok p.d env.space size (transfer p.o M n)
  have q : Safe (network p.G (transfer p.o M n)) := transfer_safe p S safe hi d
  obtain ⟨g,t⟩ := triangulation_spec p.S p.tri p.ok p.d env.space size q
  have c := pull_cost S.vertices p.S.vertices (fun x => (p.lift x).val) r.out
    (room env.space size).1
  refine ⟨?_,?_⟩
  · simp only [restore,next_out,pull,show ∀ g : X → Meter Int,
      Slots.atKey S.vertices (Slots.store S.vertices g).out = fun x => (g x).out from
        fun g => funext (Slots.load S.vertices g)]
    exact project p n g
  change Power B (r.work+1+(pull S.vertices p.S.vertices (fun x => (p.lift x).val)
    r.out).work) _
  have a : Power B r.work (request 32+10) := t
  have := env.upper
  power_setup env.space.toBase
  refine Power.down ?_ (Nat.add_le_add_left c _)
  closed_cost

def obtainPrice : Meter (Array Int) :=
  let a := addCorners S ok d lo hi env
  (restore S env a.out (pad_charge S ok d lo hi env).1).add (a.work+10)

theorem original_spec (safe : Safe (network A w)) :
    let z := obtainPrice S ok d lo hi env
    Feasible (network A w) (Slots.atKey S.vertices z.out) ∧
      Power B z.work (request 32+50) := by
  obtain ⟨size,c⟩ := pad_charge S ok d lo hi env
  obtain ⟨v,t⟩ := restore_spec S d hi env _ size safe
  refine ⟨v,?_⟩
  rw [obtainPrice,add_work]
  power_setup env.space.toBase
  closed_cost

end Diameter.Price
