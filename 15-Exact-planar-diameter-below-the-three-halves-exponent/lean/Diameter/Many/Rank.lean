module

public import Diameter.Hub.Search

@[expose] public section

/-!
# Ranking pairs of labels

Every nonzero result is one plus the position of a representative
target. Zero denotes a pair that is absent from all targets.
-/

namespace Diameter.Many

open Planar.QCircuit Cycles

variable {X : Type} {n u k : Nat}

def load (I : Index X n) (f : X → Nat) : List X → Meter (Trie Nat)
  | [] => ⟨.empty,1⟩
  | x::xs =>
    let p := load I f xs
    (p.out.put (f x) ((I.key x).val+1)).add (p.work+3)

variable (I : Index X n) (f : X → Nat)

theorem witness (xs : List X) (i : Nat) :
    let a := ((load I f xs).out.key i).out
    (a = 0 ∧ ∀ y ∈ xs, f y ≠ i) ∨
    ∃ x, f x = i ∧ a = (I.key x).val+1 := by
  induction xs with
  | nil => simp [load,Trie.key_empty]
  | cons x xs ih =>
    rw [load]
    dsimp only
    rw [Meter.add_out,Trie.key_put]
    by_cases e : f x = i
    · simp only [e,ite_true]
      exact .inr ⟨x,e,rfl⟩
    simp only [Ne.symm e,ite_false]
    rcases ih with ⟨p,q⟩|h
    · exact .inl ⟨p,by simpa only [List.forall_mem_cons] using And.intro e q⟩
    exact .inr h

def rank (I : Index X n) (f : X → Nat) (i : Nat) :=
  ((load I f I.list).out.key i).out

theorem range (i) : rank I f i ≤ n := by
  rcases witness I f I.list i with h|⟨x,_,v⟩
  · rw [rank,h.1];exact Nat.zero_le _
  rw [rank,v];exact (I.key x).isLt

theorem rank_eq (x : X) (i : Nat) :
    rank I f (f x) = rank I f i ↔ f x = i := by
  refine ⟨fun h => ?_,fun e => by rw [e]⟩
  obtain ⟨y,hy,p⟩ := (witness I f I.list (f x)).resolve_left (fun a => a.2 x (I.all x) rfl)
  unfold rank at h
  rw [p] at h
  rcases witness I f I.list i with e|⟨z,hz,q⟩
  · rw [e.1] at h;omega
  rw [q] at h
  have t : I.key y = I.key z := Fin.ext (Nat.succ.inj h)
  have eq : y = z := by rw [←I.left y,t,I.left]
  rw [←hy,eq,hz]

theorem load_cost (ok : ∀ x, f x < 2^k) (xs : List X) :
    (load I f xs).work ≤ 1+xs.length*(k+4) := by
  induction xs with
  | nil => simp [load]
  | cons x xs ih =>
    have := (load I f xs).out.put_cost ((I.key x).val+1) (ok x)
    rw [load,Meter.add_work,List.length_cons,Nat.succ_mul xs.length]
    omega

abbrev Tags := Array Nat × Array Nat

def compress (I : Index X n) (f g : X → Nat) : Meter Tags :=
  let t := load I f I.list
  let a := Slots.store I (fun x => t.out.key (f x))
  let b := Slots.store I (fun x => t.out.key (g x))
  ⟨(a.out,b.out),t.work+n+a.work+b.work+6⟩

def legalTags (I : Index X n) (t : Tags) :=
  (∀ x, Slots.atKey I t.1 x ≤ n) ∧ (∀ x, Slots.atKey I t.2 x ≤ n)

def accepts (I : Index X n) (t : Tags) (x y : X) :=
  Slots.atKey I t.1 y = Slots.atKey I t.2 x

def fee (n k : Nat) := 1+n*(k+4)+n+(2+(k+1+4)*n)+(2+(k+1+4)*n)+6

theorem compress_spec {g : X → Nat} (p : ∀ x, f x < 2^k) (q : ∀ x, g x < 2^k) :
    let a := compress I f g
    legalTags I a.out ∧ (∀ x y, accepts I a.out x y ↔ f y = g x) ∧ a.work ≤ fee n k := by
  let t := load I f I.list
  have c : t.work ≤ 1+n*(k+4) := by have := load_cost I f p I.list;rwa [I.length] at this
  have l := Slots.cost I (fun x => t.out.key_cost (p x))
  have r := Slots.cost I (fun x => t.out.key_cost (q x))
  refine ⟨?_,?_,?_⟩
  · simp only [legalTags,compress,Slots.load]
    exact ⟨fun _ => range I f _,fun _ => range I f _⟩
  · simp only [accepts,compress,Slots.load]
    exact fun x y => rank_eq I f y (g x)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right c _) l) r) _

end Diameter.Many
