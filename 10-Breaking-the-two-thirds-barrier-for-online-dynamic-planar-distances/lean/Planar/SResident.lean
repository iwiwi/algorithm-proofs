module
public import Planar.SReplacing

@[expose] public section

namespace Planar.SCPU
open Cell Credit QCircuit
variable {L : List Cell} {x y : Cell} {m n : Nat}

theorem Trie.set_space {x : Cell} (h : covers L x) (b : arena L y m) (k : Nat) :
    arena L (set x k y) (2*depth k+1+m) := by
  by_cases z : k = 0
  · rw [z,set_zero]
    exact (b.pair (keep h.tl 0)).grow (by omega)
  have a : covers L (child x k) := by unfold child;split;exact h.tl.tl;exact h.tl.hd
  have w := set_space a b (parent k)
  have q := drop z
  rw [set_ne z];unfold replace
  split
  · exact ((keep h.hd 0).pair ((keep h.tl.hd 0).pair w)).grow (by omega)
  exact ((keep h.hd 0).pair (w.pair (keep h.tl.tl 0))).grow (by omega)
termination_by k
decreasing_by exact smaller z

theorem arena.imported (u : arena [] x n) (L : List Cell) : arena L x n := by
  obtain ⟨M,h,k⟩ := u
  rw [List.append_nil] at k
  exact ⟨_,h,k.more (fun _ z => List.mem_append_left _ z)⟩

theorem sparse.space {T : Type} (e : T → Nat) (v : T → Cell) (xs : List T) {B : Nat}
    (lim : ∀ x ∈ xs, Trie.depth (e x) ≤ m)
    (h : ∀ x ∈ xs, arena [] (v x) B) :
    arena [] (sparse e v xs) (xs.length*(2*m+1+B)) := by
  induction xs with
  | nil => exact keep (x:=nil) True.intro _
  | cons x xs ih =>
    have s := ih (fun y w => lim _ (List.mem_cons_of_mem x w))
      (fun y w => h _ (List.mem_cons_of_mem x w))
    have p := h x List.mem_cons_self
    have q := lim x List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul,sparse]
    exact s.bind fun L a => (Trie.set_space a (p.imported L) (e x)).grow (by omega)

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {t s : I → Nat}
    {X Y Z : I → Cell} {A : I → Type} {e : ∀ i, A i → Nat} {xs : ∀ i, List (A i)}

def Resident (G : Ctx I) (X : I → Cell) := ∃ d, ∀ i, arena [] (X i) (G.scale d i)

def SpaceStep (G : Ctx I) (X Y : I → Cell) :=
  ∃ d, ∀ i n, arena [] (X i) n → arena [] (Y i) (n+G.scale d i)

theorem Bound.small (h : G.Bound s t) (u : G.Small t) : G.Small s := by
  obtain ⟨d,b⟩ := h
  have a : G.Small (G.scale d) := ⟨_,fun i => Nat.le_refl _⟩
  exact (a.mul (u.add (Small.const _ 1))).le b

theorem Resident.use (h : G.Resident X) (f : J → I) : (G.use f).Resident (fun j => X (f j)) := by
  obtain ⟨d,c⟩ := h
  exact ⟨d,fun j => c (f j)⟩

theorem Resident.ofBound (b : G.Small t) (k : ∀ i, arena [] (X i) (t i)) :
    G.Resident X := by
  obtain ⟨d,c⟩ := b
  exact ⟨d,fun i => (k i).grow (c i)⟩

theorem Resident.ofWeight (b : G.Small (fun i => (X i).weight)) :
    G.Resident X := ofBound b (fun _ => arena.base ..)

theorem Count.resident (b : G.Count t) : G.Resident (fun i => nat (t i)) := Resident.ofWeight b

theorem Resident.pair (u : G.Resident X) (v : G.Resident Y) :
    G.Resident (fun i => pair (X i) (Y i)) := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := v
  refine ⟨a+b+1+0+1,fun i => ((h i).pair (k i)).grow ?_⟩
  have p := G.join a b i;have q := G.join (a+b+1) 0 i;have w := G.pos 0 i;omega

theorem Resident.step (u : G.Resident X) (v : G.SpaceStep X Y) : G.Resident Y := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := v
  exact ⟨a+b+1,fun i => (k i _ (h i)).grow (G.join _ _ i)⟩

theorem SpaceStep.chain (u : G.SpaceStep X Y) (v : G.SpaceStep Y Z) : G.SpaceStep X Z := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := v
  refine ⟨a+b+1,fun i n m => (k i _ (h i _ m)).grow ?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (G.join _ _ i) _

theorem SpaceStep.refl (G : Ctx I) (X : I → Cell) : G.SpaceStep X X :=
  ⟨0,fun _ _ m => m.grow (Nat.le_add_right ..)⟩

theorem SpaceStep.right (u : G.SpaceStep X Y) (v : G.Resident Z) :
    G.SpaceStep X (fun i => pair (Y i) (Z i)) := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := v
  refine ⟨a+b+1+0+1,fun i n m => ((h i _ m).pair (k i)).grow ?_⟩
  have p := G.join a b i;have q := G.join (a+b+1) 0 i
  have r := G.pos 0 i;omega

theorem SpaceStep.left (u : G.SpaceStep X Y) (v : G.Resident Z) :
    G.SpaceStep X (fun i => pair (Z i) (Y i)) := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := v
  refine ⟨a+b+1+0+1,fun i n m => ((k i).pair (h i _ m)).grow ?_⟩
  have p := G.join a b i;have q := G.join (a+b+1) 0 i
  have r := G.pos 0 i;omega

theorem Fast.space (b : G.Fast X) : G.SpaceStep G.env X := by
  obtain ⟨p,a,h⟩ := b
  refine ⟨a+2,fun i n m => ?_⟩
  obtain ⟨k,y,u⟩ := h i
  rw [Nat.mul_one] at u
  apply m.bind
  intro L c
  apply (y.space c).grow
  rw [←G.scale_add,Nat.mul_comm]
  exact Nat.mul_le_mul u (Nat.le_trans (by decide : 4 ≤ 2^2)
    (Nat.pow_le_pow_left (G.log_pos i) _))

theorem Resident.sparse (c : G.Codes e) (m : G.Small (fun i => (xs i).length))
    (v : ∀ i, A i → Cell)
    (h : (G.atKey e xs).Resident (fun j => v j.i j.x)) :
    G.Resident (fun i => SCPU.sparse (e i) (v i) (xs i)) := by
  obtain ⟨q,t,z⟩ := c
  obtain ⟨a,b⟩ := h
  have w : G.Small (G.scale a) := ⟨_,fun i => Nat.le_refl _⟩
  apply ofBound (m.mul ((((Small.const _ 2).mul (t.add (Count.const _ 1)).log).add
    (Small.const _ 1)).add w))
  intro i
  apply SCPU.sparse.space
  · intro x _;exact log_mon (Nat.add_le_add_right (z i x) _)
  intro x p
  obtain ⟨u,v,q⟩ := List.append_of_mem p
  exact b ⟨i,x,v,⟨u,q.symm⟩⟩

end Ctx
end Planar.SCPU
