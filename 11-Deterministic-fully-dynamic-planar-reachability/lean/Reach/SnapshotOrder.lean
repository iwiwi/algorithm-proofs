module
public import Reach.ArcOrder
public import Reach.PortCapacity

@[expose] public section

/-! An unconditional ordering of the snapshot with one permanent identity arc per vertex. -/
namespace Reach.Snapshot
open Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}

def base (G : Graph n) : Graph n := fun x y => x=y ∨ G x y

def keyPins (n : Nat) : Key n → PredV (Fin n) :=
  pins Prod.fst Prod.snd

def width (n : Nat) := 60*(logScale n + 3)*radius n

def sequence (G : Graph n) (L : List (Key n)) :=
  Lists (active (base G)) L ∧ Width (keyPins n) (width n) L

theorem ceiling (P : PredV (Fin n)) : size P ≤ n := by
  obtain ⟨l,t⟩ := listing P
  rw [t.size_eq]; exact fin_capacity t.1

theorem population (n : Nat) : pop (Fin n) ≤ n := by
  rw [←size_all]; exact ceiling _

theorem base_ground (G : Graph n) : plain (base G) = ground G := by
  funext x y; apply propext
  simp only [plain,base,ground,undirected]; grind

theorem base_sub (a : planar G) (h : ∀ x y, D x y → base G x y) : allowed (plain D) := by
  have k : allowed (plain (base G)) := by rw [base_ground]; exact ground_allowed a
  exact k.sub (fun _ _ e => ⟨e.1,e.2.imp (h _ _) (h _ _)⟩)

theorem reflexive_size (n : Nat) : size (fun e : Key n => e.1=e.2) ≤ n := by
  have i : Flux.Inject (fun x : Fin n => (x,x)) := fun {_ _} h => congrArg Prod.fst h
  have g : (fun e : Key n => e.1=e.2) = ran (fun x : Fin n => (x,x)) := by
    funext e; apply propext
    rcases e with ⟨x,y⟩; simp [ran]
  rw [g,size_ran i]
  exact population _

theorem base_size (a : planar G) : size (active (base G)) ≤ 7*n := by
  let P := fun e : Key n => e.1=e.2
  have k : active (base G) ⊑ P ⋓ live G := by
    intro e h
    by_cases q : e.1=e.2
    · exact .inl q
    exact .inr ⟨q,.inl (h.resolve_left q)⟩
  have m := Nat.le_trans k.size (merge_bound P (live G))
  have l := port_capacity a
  have v : size P ≤ n := reflexive_size n
  omega

theorem ordered (a : planar G) : ∃ L, sequence G L := by
  apply arc_order (p:=Prod.fst) (q:=Prod.snd) (ground_allowed a) (ground_both _) (ground_clean _) (radius_pos n)
  · intro e h
    by_cases t : e.1=e.2
    · exact .inl t
    exact .inr ⟨t,.inl (h.resolve_left t)⟩
  · rw [Nat.pow_add]
    have l : n+2 < 2^logScale n := Nat.lt_log2_self
    have m := base_size a
    omega
  exact Nat.le_trans (ceiling _) (Nat.le_trans (by omega) (square n).1)

variable {L : List (Key n)}

theorem sequence.length (s : sequence G L) (a : planar G) : L.length ≤ 7*n :=
  s.1.size_eq ▸ base_size a

theorem sequence.loop (s : sequence G L) (x : Fin n) : (x,x) ∈ L :=
  (s.1.2 _).mpr (.inl rfl)

end Reach.Snapshot
