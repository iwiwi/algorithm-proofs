module
public import Planar.SResident

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit QPiece Target
open scoped Classical
variable {D E W : Nat}

namespace Problem
variable (a : Problem D E)
def word := a.n+2*a.r+a.W
theorem input_le {w : Weights a.m} (h : a.legal w) (i : Nat) : input a.g w i ≤ a.word := by
  have z := a.bound_code
  unfold input word r
  split
  · omega
  split
  · omega
  split
  · omega
  dsimp only
  split
  · rename_i p
    let e : Fin a.r := ⟨(i-3)/5,p⟩
    have v := z (a.g.rot (e,false))
    have u := z (a.g.rot (e,true))
    have x := (a.g.atV (e,false)).isLt
    have y := (a.g.atV (e,true)).isLt
    dsimp only [r,e] at v u x y ⊢
    split
    · omega
    · omega
    · omega
    · omega
    · split
      · rename_i q
        have := h ⟨(i-3)/5,q⟩
        omega
      omega
  exact Nat.zero_le _

theorem tape_size {w : Weights a.m} (h : a.legal w) :
    (tape a.g w).weight ≤ a.len + (a.word.log2+2)*a.len := by
  rw [tape,seq_size]
  have k := total_bound (List.range a.len)
    (w:=fun i => (nat (input a.g w i)).weight) (c:=a.word.log2+2)
    (fun i _ => Nat.add_le_add_right (log_mon (a.input_le h i)) _)
  rw [List.length_range] at k ⊢
  exact Nat.add_le_add_left k _

def ticket (W : Nat) (j : a.J) := pair (a.plan W) (nat (a.branch.tag j))
end Problem

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Problem D E}
    {w : ∀ i, Weights (a i).m} {j : ∀ i, (a i).J}

def Modest (G : Ctx I) {D E} (a : I → Problem D E) := G.Small (fun i => (a i).n)

theorem Modest.pull (b : G.Modest a) (h : Access G H f) : H.Modest (fun i => a (f i)) :=
  Small.pull (x:=fun i => (a i).n) b h
theorem Modest.sized (b : G.Modest a) : G.Sized a := Small.count b
theorem Modest.z (b : G.Modest a) : G.Small (fun i => (a i).z) :=
  Small.le b (fun i => (a i).zle)
theorem Modest.total (b : G.Modest a) : G.Small (fun i => (a i).r) :=
  (((Small.const _ D).mul b).le (fun i => (a i).sparse)).add (Small.le b (fun i => (a i).few))

theorem Modest.tape (b : G.Modest a) (l : ∀ i, (a i).legal (w i)) :
    G.Resident (fun i => SCPU.tape (a i).g (w i)) := by
  have r := b.total
  have m := (Small.const _ 3).add ((Small.const _ 5).mul r)
  have h := (Small.add b ((Small.const _ 2).mul r)).add (Small.pow b E)
  exact Resident.ofWeight ((m.add (Small.mul h.count m)).le (fun i => (a i).tape_size (l i)))

theorem Given.start (b : G.Given a w) (q : 50 ≤ W) :
    G.Fast (fun i => ((a i).first W (w i) (b.valid i)).data) := by
  have y : G.Modest a := b.small
  have p : G.Planned a W := ⟨y.sized,q,b.plan q⟩
  exact (p.first (w:=w) b.valid b.raw).quick (y.z.pow 24)

theorem Modest.plan (b : G.Modest a) (q : 50 ≤ W) :
    G.Resident (fun i => (a i).plan W) := by
  let w i : Weights (a i).m := fun _ => 0
  have u : ∀ i, (a i).legal (w i) := fun _ _ => Nat.zero_le _
  let K := G.shift (fun i => SCPU.tape (a i).g (w i))
  have v : K.Given a w := given (a:=a) (w:=w) b u K.here
  exact (b.tape (w:=w) u).step (v.plan q).space

theorem Modest.tag (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J) :
    G.Count (fun i => (a i).branch.tag (j i)) := by
  let K := G.shift (fun i => (a i).plan W)
  have v : K.Planned a W := ⟨b.sized,q,K.here⟩
  exact v.links.children.name.count j

theorem Modest.ticket (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J) :
    G.Resident (fun i => (a i).ticket W (j i)) :=
  (b.plan q).pair (b.tag q j).resident

theorem Modest.tile (b : G.Modest a) (q : 50 ≤ W)
    (h : G.Fast (fun i => (a i).ticket W (j i))) :
    G.Equipped (fun i => (a i).tile W (j i)) :=
  let v : G.Planned a W := ⟨b.sized,q,h.left⟩
  v.tile (j:=j) ⟨h.right,b.tag q j⟩

end Ctx
end Planar.SCPU
