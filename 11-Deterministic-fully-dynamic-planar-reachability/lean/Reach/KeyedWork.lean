module
public import Reach.RailStationRun

@[expose] public section

/-! Uniform tabulation by sparse integer keys with nonuniform work per key. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List Nat} {op : I → Nat → Y} {w : I → Nat → Nat}

def keyed (l : List Nat) (op : Nat → Y) :=
  table (l.map fun i => (i,op i))

omit [Store Y] in
theorem key_read {l : List Nat} {op : Nat → Y} (m : i ∈ l) :
    (keyed l op).get i = some (op i) := by
  apply table_unique
  intro y; rw [List.mem_map]
  exact ⟨fun ⟨j,_,e⟩ => by cases e; rfl,fun e => ⟨_,m,Prod.ext rfl e⟩⟩

theorem Quick.keyRead (u : Quick Γ (fun i => keyed (L i) (op i))) (q : Quick Γ a)
    (h : ∀ i, a i ∈ L i) : Quick Γ (fun i => op i (a i)) :=
  (u.get q).unwrap fun _ => key_read (h _)

theorem Quick.keyed (q : Quick Γ L) (v : Each Γ L op w) :
    Makes Γ (fun i => Alg.keyed (L i) (op i)) (fun i => tally (w i) (L i)) := by
  apply (q.thread (w:=w) (op:=fun i j => (j,op i j))
    (fun _ _ _ p h t => (t.cost _).pair (v _ _ _ p h t))).join
  intro J Δ π p s
  exact s.table.relax (by intro j; rw [List.length_map]; exact tally_length ..)

theorem Few.keyed (q : Few Γ L) (v : Each Γ L op (fun i _ => a i)) :
    Makes Γ (fun i => Alg.keyed (L i) (op i)) a :=
  (q.read.keyed @v).slow ((q.count.times _).weaken (by intro; simp only [tally_const,Nat.le_refl]))

theorem bounded.keyed (q : bounded Γ.size L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → Nat), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → bounded Δ.size (fun j => op (π j) (x j))) :
    bounded Γ.size (fun i => Alg.keyed (L i) (op i)) := by
  have u := bounded.transform (Γ:=Γ) (op:=fun i j => (j,op i j)) q
    (fun _ _ _ p m t => t.bound.pair (h _ _ _ p m t))
  exact (Ext.last (Γ:=Γ) u).table.bounded

end Reach.Alg
