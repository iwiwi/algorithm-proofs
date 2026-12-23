module

public import Diameter.Machine.TablePrograms
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Search, grouped rows and tree constructions

This stage accounts for the recursive calls inside the stack merge
and counts the table reads in the masks, including filtered lists.
-/

realize_program_with Seeded.run by pay_pass
realize_program_with Seeded.toward by pay_pass
realize_program_with Cuts.Frame.Scene.ask by pay_pass
realize_program_with Opening.Panel.initial by
  intros
  split <;> simp
realize_raw Cuts.Frame.spread
realize_program_with Cuts.Frame.board by
  intros
  simp [Cuts.Frame.spread]
  omega
realize_program_with Envelope.Shared.query by
  intro s q b
  cases q <;> simp
realize_program_with Envelope.OrderKey.before by
  intros
  split <;> simp <;> omega
realize_program_with Search.Memo.learn by
  intros
  simp only
  split <;> simp <;> omega
realize_program_with Buckets.partials by
  intros
  simp [Buckets.scan.machineCost]
  omega
realize_program_with Separator.pair by pay_pass
realize_program_with Triangulated.collect by pay_pass

realize_rec Rope.zero by
  intro b h U
  pay_cases h

realize_rec Envelope.build by
  intro X A Q h s n d rows U
  pay_cases d

realize_rec Cluster.collect by
  intro D F P t xs U
  pay_cases xs

realize_rec Rope.edit by
  intro e h a b x U
  cases h
  · simp [Safe]
  simp only
  split
  · simp [Safe]
  split
  · simp [Safe]
  cases x <;> simp [Safe,reserve,Nat.mul_add] <;> omega

realize_rec Rope.history by
  intro h b r xs U
  pay_cases xs

realize_rec Polygon.join by
  intro q n a b x y U
  cases n
  · simp [Safe]
  simp only
  cases h : (Polygon.probeGreen q a b x).out
  · cases g : (Polygon.probeRed q a b y).out
    · cases (Polygon.advance q a b x y).out <;> simp [Safe,reserve] <;> omega
    simp [Safe,reserve]
    omega
  simp [Safe,reserve]
  omega

realize_rec Polygon.build by
  intro q h l r U
  pay_cases h

realize_rec Climb.assemble by
  intro V K n h l r ls jobs U
  have a := List.length_filter_le (fun s => decide (TimeLine.fixed l r s)) jobs
  cases h <;> simp [Safe,reserve]
  · omega
  split <;> simp [Nat.mul_add] <;> omega

realize_program_with Opening.Live.augment by
  intro X Y F G u face n k o r ps
  induction ps <;> simp [mapFee,Index.length,Meter.gatherAll,Planar.Credit.total] at * <;> omega

theorem Diameter.Machine.scaleBound {a b c : Nat} (n : Nat) (h : 0 < c) (e : a ≤ b) :
    n+a*n ≤ n*(c+b) := by
  rw [Nat.mul_add,Nat.mul_comm a n]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h) (Nat.mul_le_mul_left n e)

realize_program_with Cuts.classify by
  intros
  simp [mapFee,sumOf_fixed]
  apply Nat.max_le.mpr
  refine ⟨by omega,Nat.le_trans ?_ (Nat.le_add_left ..)⟩
  apply scaleBound _ (by decide)
  apply scaleBound _ (by decide)
  apply scaleBound _ (by decide)
  omega

namespace Diameter.Machine
open Planar.Credit Cluster

theorem totalSum {X : Type} (f : X → Nat) (xs : List X) : total f xs = sumOf f xs := by
  induction xs <;> simp [total, *]

theorem selectMass {X : Type} (f g : X → Nat) (h : ∀ x, f x+1 ≤ g x)
    (p : X → Bool) (xs : List X) :
    (xs.filter p).length + sumOf f (xs.filter p) ≤ sumOf g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    cases e : p x <;> simp [e] <;> omega

theorem maskMass {D F : Type} (p : D → Bool) (a b : D → Nat) (xs : List (Row D F)) :
    max (sumOf (fun x => x.rim.length + sumOf a x.rim) xs)
       (sumOf (fun x => x.rim.length + sumOf b x.rim) (xs.map (Masks.mask p))) ≤
      total (fun d => a d + 2*b d + 4) (darts xs) := by
  let g d := a d + 2*b d + 4
  rw [totalSum,darts,sumOf_flat]
  apply Nat.max_le.mpr
  constructor
  · apply sumOf_le
    intro x _
    have e : x.rim.filter (fun _ => true) = x.rim := List.filter_eq_self.mpr (by simp)
    simpa only [e] using selectMass a g (by intro d; unfold g; omega) (fun _ => true) x.rim
  · rw [show ∀ f : Row D F → Nat, sumOf f (xs.map (Masks.mask p)) =
        sumOf (fun x => f (Masks.mask p x)) xs from fun f => by simp [sumOf,Function.comp_def]]
    apply sumOf_le
    intro x _
    exact selectMass b g (by intro d; unfold g; omega) (fun d => !p d) x.rim

theorem labelMass {D F : Type} (P : Ports D) (xs : List D) (t : Owners D F) :
    xs.length ≤ (label P none xs t).work := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [label,Meter.next_work,List.length_cons]
    have := ih (t.put (P.key x) none).out
    omega

end Diameter.Machine

realize_program_with Masks.split by
  intro D F K l r xs jobs
  let a := (Masks.mark K (TimeLine.stable l r jobs)).out
  let b := (Masks.mark K ((TimeLine.moving l r jobs).map TimeLine.Span.data)).out
  have u := maskMass (fun d => (a.key (K d)).out)
    (fun d => (a.key (K d)).work) (fun d => (b.key (K d)).work) xs
  have v := List.length_filter_le (fun x => decide (TimeLine.fixed l r x)) jobs
  have w : (TimeLine.moving l r jobs).length ≤ jobs.length := List.length_filter_le _ _
  simp [mapFee]
  unfold a b at u
  omega

realize_rec Cluster.scan by
  intro D F inst P ds t U
  cases ds
  · simp [Safe]
  rename_i d ds
  simp only
  cases ha : (Cluster.Owners.see P t d).out <;>
    cases hb : (Cluster.Owners.see P t (P.rev d)).out <;>
      simp [Safe,reserve,omitFirst.machineCost] <;> try omega
  rename_i x y
  have h := labelMass P y.rim (Cluster.label P none x.rim t).out
  omega


/-!
# An array representation for doubling

There is exactly one table of entries per round. The two reads in
a doubling step inspect the preceding table. The result exposed to
callers uses a single indexed lookup.
-/

namespace Diameter.OrbitArray

open Planar.QFace

variable {D : Type} {h : Nat} [Inhabited D]

attribute [local instance] instInhabitedEntry

def tab (I : Index D h) (g : D → Entry D) : Meter (Array (Entry D)) :=
  (Slots.store I fun x => (⟨g x,8⟩ : Meter _)).add 3

def rollArray (I : Index D h) (f : D → D) : Nat → Meter (Array (Entry D))
  | 0 => tab I (fun x => ⟨f x,x⟩)
  | n+1 =>
    let p := rollArray I f n
    (tab I (double I (Slots.atKey I p.out))).add p.work

def rebuilt (I : Index D h) (f : D → D) (n : Nat) : Meter (D → Entry D) :=
  let p := rollArray I f n
  ⟨Slots.atKey I p.out,p.work⟩

theorem rebuilt_eq (I : Index D h) (f : D → D) (n : Nat) :
    rebuilt I f n = build I f n := by
  induction n with
  | zero => simp [rebuilt,rollArray,tab,build,fill,Meter.add,Nat.add_comm]
  | succ n ih =>
    rw [build,←ih]
    simp [rebuilt,rollArray,tab,fill,Meter.add,Nat.add_comm]

realize_program tab

realize_rec rollArray by
  intro D h inst I f n U
  cases n <;> simp [Safe,reserve,tab] <;> omega

realize_program rebuilt
realize_as build by rebuilt using rebuilt_eq

end Diameter.OrbitArray
