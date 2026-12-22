module
public import Reach.PollMemory

@[expose] public section

/-! Resources available from the permanent component and the current journal. Bounds cover both a temporary read and the last edit before expiration. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

def fee (g : Source) := work g.n
def askFee (g : Source) (L : List Cmd) :=
  Rails.queryCost (Apex.rows g) (period g.n) (period g.n) (eighth g.n) (pins g L)
def editFee (g : Source) (L : List Cmd) :=
  Rails.effort (period g.n) (period g.n) (eighth g.n) (pins g L)
def prepare (g : Source) (L : List Cmd) := (pins g L,accumulate (banned L))

structure Phase (Γ : Env I) (G : I → Source) (L : I → List Cmd) : Prop where
  size : Quick Γ (fun i => (G i).n)
  kept : Quick Γ (fun i => permanent (G i))
  recent : Quick Γ L
  valid : ∀ i, Valid (G i) (L i)
  capacity : ∀ i, (L i).length ≤ period (G i).n

structure Prepared (Γ : Env I) (G : I → Source) (L : I → List Cmd) :
    Prop extends Phase Γ G L where
  lists : Quick Γ (fun i => prepare (G i) (L i))

namespace Phase
variable (q : Phase Γ G L)
include q

theorem get (p : Link Γ Δ π) : Phase Δ (fun j => G (π j)) (fun j => L (π j)) :=
  ⟨p.get q.size,p.get q.kept,p.get q.recent,fun _ => q.valid _,fun _ => q.capacity _⟩

theorem compact (i : I) : (pins (G i) (L i)).length ≤ 2 * period (G i).n := by
  rw [pins_length]; exact Nat.mul_le_mul_left _ (q.capacity _)

theorem small : bounded Γ.size (fun i => (pins (G i) (L i)).length) :=
  ((constant _ 2).mul (quick_period q.size)).bound.le q.compact

theorem extract : Makes Γ (fun i => prepare (G i) (L i)) (fun i => fee (G i)) :=
  ((make_pins q.kept.first q.recent).pair (override_cost q.recent)).relax
    (fun i => Nat.le_trans (q.capacity i) (period_le _))

theorem ask_cost : Soft Γ (fun i => askFee (G i) (L i)) (fun i => fee (G i)) :=
  ((tinyConst _ 4432).multiplied _).weaken (fun i => query_price _ (q.compact i))

theorem update_cost : Soft Γ (fun i => editFee (G i) (L i)) (fun i => fee (G i)) :=
  ((tinyConst _ 68).multiplied _).weaken (fun i => edit_price (q.compact i))

theorem build (p : Link Γ Δ π) (u : Quick Δ (fun j => prepare (G (π j)) (L (π j)))) :
    Prepared Δ (fun j => G (π j)) (fun j => L (π j)) :=
  ⟨q.get p,u⟩

end Phase

end
end Reach.Poll
