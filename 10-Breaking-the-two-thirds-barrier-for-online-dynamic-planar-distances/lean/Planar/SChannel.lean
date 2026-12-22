module
public import Planar.SLayers

@[expose] public section

namespace Planar.SCPU
open Cell QPiece RExtension

variable {A : Type}
def rank (e : A → Nat) (x : A) : List A → Nat
  | [] => 0
  | y::ys => if e x = e y then 0 else rank e x ys+1

theorem rank_le (e : A → Nat) (x : A) (l : List A) : rank e x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => rw [rank,List.length_cons];split <;> omega

theorem rank_at (e : A → Nat) (one : ∀ x y, e x = e y → x = y) (x : A) {l : List A}
    (m : x ∈ l) : rank e x l < l.length ∧ l[rank e x l]? = some x := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [rank];split
    · rename_i h;rw [one _ _ h];simp
    · rename_i h
      have u := ih ((List.mem_cons.mp m).resolve_left (fun t => h (congrArg _ t)))
      simpa using u

namespace Atlas
variable {p : Piece} (a : Atlas p) (W : Nat) (j k : p.F)
def slot := rank a.f j a.holes * W + rank a.f k a.holes

def vacant (p : Piece) : Sign p.A := ⟨fun _ => 0,by intro;simp,by intro;omega⟩

def channels (i : Nat) : Sign p.A :=
  match a.holes[i/W]?,a.holes[i%W]? with
  | some j,some k => (a.path j k).toSign
  | _,_ => vacant p

theorem find (w : a.holes.length ≤ W) (q : j ∈ a.holes) (t : k ∈ a.holes) :
    a.slot W j k < W*W ∧ a.channels W (a.slot W j k) = (a.path j k).toSign := by
  obtain ⟨v,f⟩ := rank_at a.f a.face j q
  obtain ⟨u,g⟩ := rank_at a.f a.face k t
  have h : a.slot W j k < (rank a.f j a.holes+1)*W := by rw [slot,Nat.succ_mul];omega
  have d : a.slot W j k / W = rank a.f j a.holes := Nat.div_eq_of_lt_le (Nat.le_add_right ..) h
  have r := Nat.div_add_mod (a.slot W j k) W
  rw [d,Nat.mul_comm] at r
  have l : a.slot W j k % W = rank a.f k a.holes := Nat.add_left_cancel r
  refine ⟨Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.le_trans v w)),?_⟩
  rw [channels,d,l,f,g]
end Atlas

namespace Pane
variable (b : Pane) (W : Nat) (j k : b.p.F) (x y : b.p.V)
def packed := b.tower (b.a.channels W) (W*W)

theorem base :
    rewind b.pad b.p.h (W*W) 0 ((b.packed W).cost x y) = b.cost x y :=
  b.undo_all ..

theorem recover (w : b.a.holes.length ≤ W) (q : j ∈ b.a.holes) (t : k ∈ b.a.holes) :
    let i := b.a.slot W j k
    let z := (b.packed W).cost x y
    ((radix b.pad b.p.h:Int)*↑(rewind b.pad b.p.h (W*W) 0 z) +
     (b.pad:Int)*digit (enlarge b.pad b.p.h i) b.p.h
      (rewind b.pad b.p.h (W*W) i z)
      (rewind b.pad b.p.h (W*W) (i+1) z)).toNat = b.raised j k x y := by
  obtain ⟨h,a⟩ := b.a.find W j k w q t
  dsimp only [packed]
  rw [b.reconstruct _ (W*W) _ _ h,a]
  rfl
end Pane

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type}
  {e : ∀ i, A i → Nat} {L : ∀ i, List (A i)} {x : ∀ i, A i}

theorem Roster.rank (r : G.Roster e L) (u : G.Small (fun i => (L i).length))
    (m : G.Idx (fun i => e i (x i))) : G.Idx (fun i => SCPU.rank (e i) (x i) (L i)) := by
  let v := fun i l => nat (SCPU.rank (e i) (x i) l)
  let C := fun i y => nat (e i y)
  have w : G.Paid (fun i => v i (L i)) (fun i => (L i).length) := by
    apply foldLinear (A:=A) (code:=C) (L:=L) r.list v (Idx.const _ 0).1
    let H := G.withTail L C v
    have a := tail_access G L C v
    have n : H.Idx (fun i => SCPU.rank (e i.i) (x i.i) i.xs) :=
      ⟨H.here.right,((u.pull (r.access.comp a)).le (fun i =>
        Nat.le_trans (rank_le ..) i.tail.length_le)).count⟩
    have t := (m.pull (r.access.comp a)).eq (r.code.pull a)
    refine (Idx.choose t (Idx.const _ 0) n.increment).1.same ?_
    intro i;simp [v,SCPU.rank]
  exact ⟨w.quick u,(u.le (fun _ => rank_le ..)).count⟩

end Ctx
end Planar.SCPU
