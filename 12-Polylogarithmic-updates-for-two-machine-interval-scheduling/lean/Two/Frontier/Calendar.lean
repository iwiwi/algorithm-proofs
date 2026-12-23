module
public import Two.Frontier.TravelTree

@[expose] public section
namespace Two.Calendar
open Agenda Machine

def size (l : List Nat) := charge l (fun i => 2^i)

def add (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::l => if x=y then add (x+1) l else x::y::l

def schedule : List Nat → Agenda
  | [] => initial
  | x::l => ⟨l.length+2,fun i => if i≤l.length+1 then (schedule l).factor i else 2*x+i⟩

def tick (l : List Nat) := add 0 l
def retain (l : List Nat) := (tick l).length

variable {l : List Nat} {H x : Nat}

theorem total (x : Nat) (l : List Nat) : size (add x l)=size l+2^x := by
  induction l generalizing x with
  | nil => simp [size,add]
  | cons y l ih =>
    rw [add]
    split
    next h => rw [ih,h,Nat.pow_succ]; simp only [size,charge_cons]; omega
    simp [size,Nat.add_comm]

theorem age (l : List Nat) : size (tick l)=size l+1 := total ..

theorem ordered (w : l.Pairwise (· < ·)) (u : ∀ y ∈ l, x≤y) : (add x l).Pairwise (· < ·) := by
  induction l generalizing x with
  | nil => simp [add]
  | cons y l ih =>
    obtain ⟨k,b⟩ := List.pairwise_cons.mp w
    rw [add]
    split
    next h => exact ih b (fun i m => by rw [h]; exact k i m)
    next h =>
      have z := u y (.head _)
      apply List.pairwise_cons.mpr
      refine ⟨?_,w⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · omega
      exact Nat.lt_trans (by omega : x<y) (k i m)

theorem ready (w : l.Pairwise (· < ·)) : (tick l).Pairwise (· < ·) :=
  ordered w (fun _ _ => Nat.zero_le _)

theorem rank (m : x ∈ l) : x<bits (size l) := by
  have g : 2^x < 2^((size l).log2+1) :=
    Nat.lt_of_le_of_lt (charge_mem m (fun x => 2^x)) (twoBound (size l))
  have a : x<(size l).log2+1 :=
    Nat.lt_of_not_ge fun b => Nat.not_le_of_gt g (Nat.pow_le_pow_right (by decide : 0<2) b)
  simp only [bits,Int.natAbs_natCast]; omega

@[simp] theorem length (l : List Nat) : (schedule l).len=l.length+1 := by cases l <;> rfl

theorem values (l : List Nat) (i : Nat) (h : i ≤ (schedule l).len) :
    ((schedule l).factor i=1 ∧ i ≤ 1) ∨ ∃ x∈l, (schedule l).factor i=2*x+i := by
  induction l with
  | nil => exact .inl ⟨rfl,h⟩
  | cons y l ih =>
    rw [schedule]; simp only
    split
    next e =>
      exact (ih (by rw [length]; exact e)).imp id (fun ⟨x,m,r⟩ => ⟨x,.tail _ m,r⟩)
    exact .inr ⟨y,.head _,rfl⟩

theorem valid (w : l.Pairwise (· < ·)) (g : 3*bits (size l)+1 ≤ H) : (schedule l).Valid H := by
  have y := ranks_bound id w (lo:=0) (hi:=bits (size l)) (fun x m => ⟨Nat.zero_le _,rank m⟩)
  refine ⟨by rw [length]; omega,by rw [length]; omega,?_,?_,?_⟩
  · intro i _ t
    rcases values l i t with ⟨a,r⟩|⟨x,_,a⟩ <;> omega
  · intro i s t
    rcases values l i t with ⟨a,r⟩|⟨x,_,a⟩ <;> omega
  intro i _ t
  rcases values l i t with ⟨a,r⟩|⟨x,u,a⟩
  · omega
  have := rank u
  rw [length] at t
  omega

theorem suffix (l : List Nat) (x : Nat) :
    let y := add x l
    let k := y.length
    1 ≤ k ∧ k ≤ (schedule l).len ∧ 2*x+(schedule l).len+1+((schedule l).len-k) ≤ (schedule y).factor (k+1) ∧
    (∀ i, i ≤ k → (schedule l).factor i=(schedule y).factor i) ∧
    (∀ i, k < i → i ≤ (schedule l).len →
      (schedule l).factor i + (i-k) ≤ (schedule y).factor (k+1)) := by
  dsimp only
  induction l generalizing x with
  | nil => simp [add,schedule,initial]; constructor <;> intros <;> omega
  | cons z l ih =>
    rw [add]
    split
    next a =>
      subst z
      obtain ⟨p,b,c,d,e⟩ := ih (x+1)
      rw [length] at b c e
      rw [length,List.length_cons]
      refine ⟨p,by omega,by omega,?_,?_⟩
      · intro i u
        simp only [schedule,ite_eq_left (Nat.le_trans u b)]
        exact d i u
      intro i u t
      by_cases y : i≤l.length+1
      · simp only [schedule,ite_eq_left y]; exact e i u y
      simp only [schedule,ite_eq_right y]; omega
    · rw [length]
      simp only [List.length_cons]
      refine ⟨by omega,Nat.le_refl _,?_,?_,by intros; omega⟩
      · rw [schedule]; simp [Nat.not_succ_le_self] <;> omega
      intro i u
      conv => rhs; rw [schedule]
      simp only [List.length_cons,ite_eq_left u]

theorem step (w : l.Pairwise (· < ·)) (g : 3*bits (size l+1 : Nat)+1 ≤ H) :
    Next H (schedule l) (schedule (tick l)) (retain l) := by
  obtain ⟨a,b,_,d,e⟩ := suffix l 0
  exact ⟨valid w (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (bits_succ _)) _) g),
    valid (ready w) (by rw [age]; exact g),a,b,length _,fun i _ => d i,e⟩

end Two.Calendar
