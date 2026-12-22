module
public import Reach.ReadClasses

@[expose] public section

/-! Passing between numerical and abstract vertex lists without changing their lengths. -/
namespace Reach.RingCode
open Flux Tape Alg
variable {X Y V E F : Type} {A B : List X} {s : X → X} {j : X → Nat}
  {x y : X} {u v i : Nat} {T : Tree Nat} {G : Wave.Arcs} {M : List Nat}

theorem list_le (h : A.Nodup) (g : A ⊆ B) : A.length ≤ B.length := by
  classical
  obtain ⟨C,k⟩ := take_labels h g
  have := k.length_eq
  rw [List.length_append] at this
  omega

theorem full_size (h : Universe A) (k : Universe B) : A.length = B.length :=
  Nat.le_antisymm (list_le h.unique (fun _ _ => k.all _)) (list_le k.unique (fun _ _ => h.all _))

theorem enumeration (h : Inject j) (g : ∀ i, i ∈ M ↔ ∃ x, j x = i)
    (a : X) : ∃ L, Universe L ∧ uniques M = L.map j := by
  obtain ⟨L,e⟩ := Process.shorten (f:=j) (p:=uniques M) fun i k => by
    obtain ⟨x,w⟩ := (g i).mp (unique_mem.mp k)
    exact ⟨x,w.symm⟩
  have m (x : X) : x ∈ L := by
    have q := unique_mem.mpr ((g (j x)).mpr ⟨x,rfl⟩)
    rw [e] at q
    obtain ⟨y,b,t⟩ := List.mem_map.mp q
    exact h t ▸ b
  exact ⟨L,⟨Process.distinct_of_map j (e ▸ unique_nodup M),m,a,m a⟩,e⟩

theorem relist [DecidableEq V] [DecidableEq F] {p : Ends V E} {d : Ends F E}
    {L : List E} {U U' : List V} {W W' : List F}
    (h : Sphere p d L U W) (a : Universe U') (b : Universe W') :
    Sphere p d L U' W' :=
  { h with vertices := a, faces := b, euler := by rw [full_size a h.vertices,full_size b h.faces,h.euler] }

theorem front (h : Universe A) (j : X → Nat) :
    ∃ a, (A.map j).headD 0 = j a := by
  cases A with
  | nil => have := h.root; simp at this
  | cons a l => exact ⟨a,rfl⟩

end Reach.RingCode
