module
public import Reach.ReplayDrawing

@[expose] public section

/-! Resolve the private hubs into an explicit list of links for tiny regression instances. Neither of the time bounds uses this test representation. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Std Sweeps
abbrev Pairs := List (Nat × Nat)
abbrev Buckets := HashMap Nat (List Nat)

def push (D : Buckets) (a : Nat × Nat) := D.insert a.2 (a.1 :: D.getD a.2 [])

theorem buckets (L : Pairs) (D : Buckets) :
    y ∈ (L.foldl push D).getD i [] ↔ (y,i) ∈ L ∨ y ∈ D.getD i [] := by
  induction L generalizing D with
  | nil => simp
  | cons z L ih =>
    simp only [List.foldl_cons,ih,push,HashMap.getD_insert,beq_iff_eq,List.mem_cons]
    obtain ⟨a,b⟩ := z
    split <;> simp only [List.mem_cons,Prod.mk.injEq] <;> grind

def unroll (W : Hub.Wiring) :=
  let D := W.2.foldl push (∅ : Buckets)
  W.1.flatMap (fun a => (D.getD a.2 []).map (fun b => (a.1,b)))

theorem unroll_iff (W : Hub.Wiring) :
    (x,y) ∈ unroll W ↔ Hub.link W x y := by
  simp only [unroll,List.mem_flatMap,List.mem_map,Prod.mk.injEq,buckets,
    HashMap.getD_empty,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨a,k⟩,p,b,q,rfl,rfl⟩
    exact ⟨k,p,q⟩
  rintro ⟨k,p,q⟩
  exact ⟨(x,k),p,y,q,rfl,rfl⟩

def distinct (L : Pairs) : Pairs :=
  L.foldl (fun t z => if z ∈ t then t else z::t) []

theorem distinct_iff (L : Pairs) (p : Nat × Nat) :
    p ∈ distinct L ↔ p ∈ L := by
  suffices ∀ t : Pairs, p ∈ L.foldl (fun t z => if z ∈ t then t else z::t) t ↔
      p ∈ L ∨ p ∈ t by simpa [distinct] using this []
  induction L with
  | nil => simp
  | cons a L ih =>
    intro t
    rw [List.foldl_cons,ih]
    split <;> simp only [List.mem_cons] <;> grind

def compact (W : Hub.Wiring) : Hub.Wiring :=
  let P := distinct (unroll W)
  (P,(uniques (P.map Prod.snd)).map (fun y => (y,y)))

theorem compact_exact (W : Hub.Wiring) :
    Hub.link (compact W) = Hub.link W := by
  funext x y
  apply propext
  rw [←unroll_iff W,←distinct_iff]
  simp only [Hub.link,compact,List.mem_map,unique_mem,Prod.mk.injEq]
  constructor
  · rintro ⟨i,m,b,_,rfl,rfl⟩
    exact m
  intro h
  exact ⟨_,h,_,⟨_,h,rfl⟩,rfl,rfl⟩

def shrink (W : Mesh) : Mesh := (compact W.1,compact W.2)

theorem shrink_exact (W : Mesh) : net (shrink W) = net W := by
  funext x y
  simp only [net,channel,shrink]
  split <;> rw [compact_exact]

theorem shrink_ok {G : Signs.Net Nat} {T : PredV Nat} {W : Mesh}
    (q : Weld.Holds G T W) : Weld.Holds G T (shrink W) := by
  constructor
  · rw [shrink_exact]; exact q.cert
  rw [shrink_exact]; exact q.exact

end Reach.Replay
