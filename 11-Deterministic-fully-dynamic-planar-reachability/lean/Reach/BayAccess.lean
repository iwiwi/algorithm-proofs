module
public import Reach.BayOrder

@[expose] public section

/-! Building the live-dart dictionary and chasing the first cycle. Repeated input rows are harmless. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

theorem fast_keep (q : Quick Γ t) : Quick Γ (fun i => keep (t i)) :=
  q.second.second.second.second.second.second

theorem fast_blank (Γ : Env I) : Quick Γ (fun _ => blank) :=
  let z := constant Γ 0
  z.pair (z.pair (z.pair (z.pair (z.pair (z.pair (flag _ false))))))

theorem fast_get (q : Quick Γ D) (h : Quick Γ x) : Quick Γ (fun i => get (D i) (x i)) :=
  (q.get h).getD (fast_blank _)

theorem fast_jump (q : Quick Γ D) : Access Γ (fun i => jump (D i)) :=
  fun _ _ _ p z => (fast_get (p.get q) z).second.second.first

theorem make_dir (s : Quick Γ S) :
    Makes Γ (fun i => directory (S i)) (fun i => (S i).length) := by
  apply (s.map (m:=fun _ a => (a.1,a)) (fun _ _ _ _ _ q => q.first.pair q)).join
  intro J Δ π p t
  exact t.table.relax (by intro; simp)

theorem make_pins (s : Quick Γ S) :
    Makes Γ (fun i => pins (S i)) (fun i => (S i).length) := by
  apply (s.filter (m:=fun _ a => !keep a) (fun _ _ _ _ _ q => (fast_keep q).neg)).join
  intro J Δ π p t
  exact (t.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ q => q.first)).relax
    (fun _ => List.length_filter_le ..)

theorem pin_count (S) : (pins S).length ≤ S.length := by
  rw [pins,List.length_map]; exact List.length_filter_le ..

theorem make_scan (s : Quick Γ S) (t : Quick Γ (fun i => directory (S i)))
    (p : Quick Γ v) (e : ∀ i, Works (S i)) (k : ∀ i, v i ⊆ pins (S i)) :
    Makes Γ (fun i => scan (directory (S i)) (v i)) (fun i => (S i).length) := by
  apply p.listCases
  · intro J Δ π u z
    exact ((empty Δ (X:=Nat)).congr (by intro i; rw [z]; rfl)).cost _
  intro J Δ π x r u z q _
  have w (j) : x j ∈ pins (S (π j)) := k _ (by rw [z]; exact .head _)
  have o j := e (π j) _ (w j)
  have b : bounded Γ.size (fun i => slots (S i)) :=
    (s.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ y => y.first)).bounded
  have y : bounded Δ.size (fun j => orbit (directory (S (π j))) (x j)) :=
    (u.small b).subset (fun j => (o j).2)
  exact ((Chase.run_circle (f:=fun j => jump (directory (S (π j)))) (fast_jump (u.get t))
    q y (fun j => (o j).1)).relax (b:=fun j => (S (π j)).length)
    (fun j => (e _).orbit_size (w j))).congr (by intro j; rw [z]; rfl)

end Reach.Bay
