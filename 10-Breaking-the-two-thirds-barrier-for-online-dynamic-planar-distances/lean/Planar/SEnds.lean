module
public import Planar.SOrder

@[expose] public section

namespace Planar.SCPU
open Cell QBox
namespace Ends

def side (right : Bool) : List Nat → Nat
  | [] => 0
  | x::xs =>
    if xs.isEmpty then x else if right then max x (side right xs) else min x (side right xs)

theorem side_mem (r : Bool) {Y : List Nat} (m : Y ≠ []) : side r Y ∈ Y := by
  induction Y with
  | nil => contradiction
  | cons x xs ih =>
    by_cases y : xs = []
    · subst xs;simp [side]
    have := ih y
    rw [side,ite_eq_right (by simpa using y),List.mem_cons]
    split
    · rcases Nat.le_total x (side r xs) with h|h
      · exact .inr (by rw [Nat.max_eq_right h];assumption)
      · exact .inl (Nat.max_eq_left h)
    · rcases Nat.le_total x (side r xs) with h|h
      · exact .inl (Nat.min_eq_left h)
      · exact .inr (by rw [Nat.min_eq_right h];assumption)

theorem low {Y : List Nat} {j : Nat} (m : j ∈ Y) : side false Y ≤ j := by
  induction Y with
  | nil => contradiction
  | cons x xs ih =>
    by_cases y : xs = []
    · subst xs;simp [side] at *;omega
    simp [side,y]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := ih m;omega

theorem high {Y : List Nat} {j : Nat} (m : j ∈ Y) : j ≤ side true Y := by
  induction Y with
  | nil => contradiction
  | cons x xs ih =>
    by_cases y : xs = []
    · subst xs;simp [side] at *;omega
    simp [side,y]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := ih m;omega

theorem side_le (r : Bool) {Y : List Nat} {n : Nat} (h : inside Y n) : side r Y ≤ n := by
  by_cases m : Y = []
  · subst Y;exact Nat.zero_le _
  exact Nat.le_of_lt (h _ (side_mem r m))

theorem stable_iff {p : Plane} {b : Bands p} {X Y : List Nat} {i : Nat} (c : Int)
    (v : Data b X Y) (m : Y ≠ []) (u : i ∈ X) :
    stable b Y i c ↔ b.w i (side false Y) = c ∧ b.w i (side true Y) = c := by
  have e := v.ends u (side_mem false m) (side_mem true m) (fun _ => low) (fun _ => high)
  exact ⟨fun y => ⟨y _ (side_mem _ m),y _ (side_mem _ m)⟩,
    fun y j z => ((e.mpr (y.1.trans y.2.symm)) j z).trans y.1⟩

theorem mixed_iff {p : Plane} {b : Bands p} {X Y : List Nat} {i : Nat}
    (v : Data b X Y) (m : Y ≠ []) (u : i ∈ X) :
    mixed b Y i ↔ b.w i (side false Y) ≠ b.w i (side true Y) :=
  v.check u (side_mem false m) (side_mem true m) (fun _ => low) (fun _ => high)

theorem empty (p : Plane) (b : Bands p) (X : List Nat) :
    pass b X [] = [] ∧ levels b X [] = [⟨X,[]⟩,⟨X,[]⟩,⟨X,[]⟩] := by
  simp [pass,levels,colored,mixed,stable,QOrder.part]

end Ends

namespace Ctx

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {n : I → Nat} {X Y : I → List Nat}
    {p : I → Plane} {b : ∀ i, Bands (p i)}

theorem Fast.listEmpty {A : I → Type} {L : ∀ i, List (A i)} {code : ∀ i, A i → Cell}
    (q : G.Fast (fun i => seq (code i) (L i))) :
    G.Test (fun i => (L i).isEmpty) :=
  q.empty.same (by intro i;cases L i <;> rfl)

theorem side (r : Bool) (y : G.Fast (fun i => seq nat (Y i)))
    (c : G.Count n) (w : ∀ i, inside (Y i) (n i)) :
    G.Paid (fun i => nat (Ends.side r (Y i))) (fun i => (Y i).length) := by
  let f := fun (_ : I) xs => pair (bit (List.isEmpty xs)) (nat (Ends.side r xs))
  have v : G.Paid (fun i => f i (Y i)) (fun i => (Y i).length) := by
    apply foldLinear (A:=fun _ => Nat) (code:=fun _ => nat) (L:=Y) y f
      ((Test.const G true).asFast.pair (Idx.const G 0).1)
    let H := G.withTail (A:=fun _ => Nat) Y (fun _ => nat) f
    have j : Access G H Item.i := ⟨fun _ => rfl,H.here.left.left⟩
    have l := c.pull j
    have a : H.Idx Item.x := ⟨H.here.left.right,l.mono (fun i => Nat.le_of_lt (w _ _ i.mem))⟩
    have t : H.Idx (fun v => Ends.side r v.xs) :=
      ⟨H.here.right.right,l.mono (fun i => Ends.side_le _
        (fun x m => w _ _ (i.tail.subset m)))⟩
    have e : H.Test (fun v => v.xs.isEmpty) := H.here.right.left
    have z := Idx.choose e a (Idx.choose (Test.const H r) (a.max t) (a.min t))
    exact H.null.pair z.1
  exact v.right

structure BandsAt (G : Ctx I) {p : I → Plane} (b : ∀ i, Bands (p i)) (X Y : I → List Nat) : Prop where
  data : ∀ i, Data (b i) (X i) (Y i)
  top : G.Num (fun i => (b i).top)
  wind : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j k : J → Nat⦄,
    Access G H f → H.Idx j → H.Idx k → (∀ i, j i ∈ X (f i)) → (∀ i, k i ∈ Y (f i)) →
    H.Num (fun w => (b (f w)).w (j w) (k w))

theorem BandsAt.pull (a : G.BandsAt b X Y) (u : Access G H f)
    {U V : J → List Nat} (m : ∀ j, U j ⊆ X (f j)) (n : ∀ j, V j ⊆ Y (f j)) :
    H.BandsAt (p:=fun j => p (f j)) (fun j => b (f j)) U V :=
  ⟨fun j => (a.data _).sub (m j) (n j),a.top.pull u,
    fun ⦃_ _ _ _ _⦄ v r s l t => a.wind (u.comp v) r s
      (fun _ => m _ (l _)) (fun _ => n _ (t _))⟩

end Ctx
end Planar.SCPU
