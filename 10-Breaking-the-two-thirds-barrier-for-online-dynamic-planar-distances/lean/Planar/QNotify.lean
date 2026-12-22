module
public import Planar.QHub

@[expose] public section

namespace Planar.QFast.Book
open Planar.QMinimum Planar.QMinimum.Tree Planar.Credit Planar.QCircuit

variable {V : Type} (b : Book V) (x : Hub)
    {H i k a : Nat}

def slots (i : Nat) := (List.range (b.get i).size).map (Prod.mk i)
def keys := (List.range b.count).flatMap b.slots
def volume := total (fun i => (b.get i).size) (List.range b.count)

theorem subkeys (L : List Nat) (k : Key) :
    k ∈ L.flatMap b.slots ↔ k.1 ∈ L ∧ k.2 < (b.get k.1).size := by
  obtain ⟨i,j⟩ := k
  simp [slots]

theorem all (k : Key) : k ∈ b.keys ↔ b.has k := by simp [keys,b.subkeys,has]

theorem listed (L : List Nat) (q : L.Nodup) : (L.flatMap b.slots).Nodup := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨fresh,v⟩ := List.nodup_cons.mp q
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨map_nodup List.nodup_range
      (by intro x y e; cases e;rfl),ih v,?_⟩
    rintro p m z h rfl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact fresh ((b.subkeys L _).mp h).1

theorem distinct : b.keys.Nodup := b.listed _ List.nodup_range

theorem count_keys : b.keys.length = b.volume := by
  unfold keys volume
  generalize List.range b.count = L
  induction L with
  | nil => rfl
  | cons x L ih => simp [total,slots] at ih ⊢;exact ih

def batch (a : Nat) : List Key → Hub → Hub
  | [],y => y
  | k::ks,y => batch a ks (b.step y k a)

theorem seen_batch (a : Nat) (ks : List Key) (k : Key) :
    seen (b.batch a ks x) k = if k ∈ ks then some a else seen x k := by
  induction ks generalizing x with
  | nil => simp [batch]
  | cons z ks ih =>
    rw [batch,ih,b.step_seen]
    simp only [List.mem_cons]
    split <;> split <;> grind

variable {b x} {ks : List Key}
theorem Ok.batch (p : b.Ok x) (q : b.valid H) (a : Nat)
    (f : ∀ k ∈ ks, b.has k ∧ seen x k = none) (u : ks.Nodup) :
    b.Ok (b.batch a ks x) := by
  induction ks generalizing x with
  | nil => exact p
  | cons k ks ih =>
    obtain ⟨ne,w⟩ := List.nodup_cons.mp u
    obtain ⟨h,y⟩ := f k List.mem_cons_self
    refine ih (p.next q h y a) ?_ w
    intro z m
    rw [step_seen,ite_eq_right (show z ≠ k by intro e;subst z;contradiction)]
    exact f z (List.mem_cons_of_mem _ m)

variable [DecidableEq V]

def alter {α β : Type} [DecidableEq α] (f : α → β) (x : α) (v : β) := fun y => if y=x then v else f y


structure Directory (V : Type) where
  atV : V → List Key
  length : Nat

def makeIndex (f : Key → V) : List Key → Directory V
  | [] => ⟨fun _ => [],0⟩
  | k::ks =>
    let d := makeIndex f ks
    let dir := d.atV
    let x := f k
    let entries := k::dir x
    ⟨alter dir x entries,d.length + 1⟩

def register (f : Key → V) (L : List Key) := (makeIndex f L).atV

def index (b : Book V) := register b.atKey b.keys

theorem reg_eq (f : Key → V) (L : List Key) (v : V) :
    register f L v = L.filter (fun k => decide (f k = v)) := by
  unfold register
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases u : f k = v
    · simp [makeIndex,alter,u,ih]
    · simp [makeIndex,alter,u,Ne.symm u,ih]

theorem mem_index (k : Key) (v : V) : k ∈ b.index v ↔ b.has k ∧ b.atKey k = v := by
  simp [index,reg_eq,b.all]

theorem indexed_once (b : Book V) (v : V) : (b.index v).Nodup := by
  rw [index,reg_eq];exact b.distinct.filter _

def Agrees (b : Book V) (x : Hub) (r : QSettle.Labels V) :=
  ∀ k, b.has k → seen x k = r (b.atKey k)

def signal (b : Book V) (x : Hub) (v : V) (a : Nat) := b.batch a (b.index v) x

variable {r : QSettle.Labels V} {v : V}

theorem Agrees.fresh (g : b.Agrees x r) (h : r v = none) :
    ∀ k ∈ b.index v, b.has k ∧ seen x k = none := by
  intro k m
  obtain ⟨w,e⟩ := (mem_index _ _).mp m
  exact ⟨w,by rw [g k w,e,h]⟩

theorem Agrees.signal (g : b.Agrees x r) (a : Nat) :
    b.Agrees (b.signal x v a) (alter r v (some a)) := by
  intro k m
  rw [Book.signal,b.seen_batch,g _ m,alter]
  simp [mem_index,m]

theorem notify_once (L : List V) (u : L.Nodup) :
    total (fun v => (b.index v).length) L ≤ b.volume := by
  let w := fun (v : V) (k : Key) => if b.atKey k = v then 1 else 0
  have eq v : (b.index v).length = total (w v) b.keys := by
    rw [index,reg_eq]
    generalize b.keys = ks
    induction ks with
    | nil => rfl
    | cons k ks ih => by_cases p : b.atKey k = v <;> simp [p,w,total] at * <;> omega
  simp only [eq]
  rw [total_swap]
  have small : ∀ k ∈ b.keys, total (fun v => w v k) L ≤ 1 :=
    fun k _ => by
      clear eq
      induction L with
      | nil => exact Nat.zero_le _
      | cons v L ih =>
        obtain ⟨ne,f⟩ := List.nodup_cons.mp u
        rw [total]
        by_cases e : b.atKey k = v
        · have a := total_zero L (fun x => w x k) (fun x m => ite_eq_right (fun z => ne (by rwa [←e,z])))
          rw [a];simp [w,e]
        · rw [show w v k = 0 from ite_eq_right e,Nat.zero_add];exact ih f
  simpa only [Nat.one_mul,b.count_keys] using total_bound b.keys small

end Planar.QFast.Book
