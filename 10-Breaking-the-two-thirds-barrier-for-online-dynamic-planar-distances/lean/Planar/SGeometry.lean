module
public import Planar.SBase

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout

structure Room (s : Site) (q : Branch s) (d z k : Nat) : Prop where
  fit : fits s.p d (z^(k+1))
  len : q.C.len ≤ 1 + 4*d*z^2
  dim : q.C.dimension ≤ 4*floorSize d*z^(k+2)

variable {d z k W : Nat} {s : Site} {q : Branch s}

theorem Room.ofFrontier (fit : fits s.p d (z^(k+1)))
    (pos : 0 < z) (h : 0 < d) (m : fuel s.p .holes ≤ d)
    (u : Frontier d (z^k) s.p .holes) (e : q.C = u.pack) : Room s q d z k := by
  have v : 0 < z^k := Nat.pow_pos pos
  obtain ⟨_,r,y⟩ := u.local_bound v h m (Nat.pow_le_pow_right pos (Nat.le_succ k)) fit
  refine ⟨fit,?_,?_⟩
  · rw [e]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos v v)
    apply Nat.le_trans y
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [e]
    apply Nat.le_of_mul_le_mul_left _ v
    apply Nat.le_trans r
    rw [area,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

namespace Ladder

def Fits (d z : Nat) : {s : Site} → {k : Nat} → Ladder W s k → Prop
  | s,0,_ => fits s.p d 1
  | s,k+1,node q a => Room s q d z k ∧ ∀ i, Fits d z (a i)

theorem Fits.top {a : Ladder W s k} (u : a.Fits d z) : fits s.p d (z^k) := by
  cases a with
  | bottom _ => exact u
  | node q a => exact u.1.fit

theorem Fits.room {a : Ladder W s (k+1)} (u : a.Fits d z) : Room s a.branch d z k := by
  cases a;exact u.1

theorem Fits.child {a : Ladder W s (k+1)} (u : a.Fits d z) (i) :
    (a.next i).Fits d z := by cases a;exact u.2 _

end Ladder
end Planar.SCPU

namespace Planar.SCPU.Ctx
open QPiece QCircuit
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {W k : Nat} {s : I → Site} {q : ∀ i, Branch (s i)}
   {a : ∀ i, Ladder W (s i) k} {z d : I → Nat}

theorem Small.floor (a : G.Small d) : G.Small (fun i => floorSize (d i)) := by
  have u := (Small.const G 100000).mul (a.add (Small.const G 1))
  exact u.mul u

theorem Links.spread (u : G.Links q) (p : G.Small d) (v : ∀ i, Room (s i) (q i) (d i) (z i) k) :
    G.Spread q z k := by
  refine ⟨u,Bound.product p.floor ?_,
    Bound.product ((Small.const G 1).add ((Small.const G 4).mul p)) ?_,
    Bound.product ((Small.const G 4).mul p.floor) ?_⟩
  · intro i;rw [(s i).marks]
    exact Nat.le_trans (s i).p.visible (Nat.le_trans (v i).fit.2
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · intro i
    apply Nat.le_trans (v i).len
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add];omega
  · intro i
    exact Nat.le_trans (v i).dim (Nat.mul_le_mul_left _ (Nat.le_succ _))

def built : (k : Nat) → {I : Type} → (G : Ctx I) → {s : I → Site} →
    (∀ i, Ladder W (s i) k) → Prop
  | 0,_,G,s,_ => G.Scene s W
  | k+1,_,G,s,a =>
    G.Scene s W ∧ G.Links (s:=s) (fun i => (a i).branch) ∧
    ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → _⦄ ⦃j : ∀ l, (a (f l)).branch.C.I⦄,
      Access G H f → H.Idx (fun l => (a (f l)).branch.tag (j l)) →
      built k H (s:=fun l => (a (f l)).branch.sub W (j l)) (fun l => (a (f l)).next (j l))

abbrev Built (G : Ctx I) {W k : Nat} {s : I → Site} (a : ∀ i, Ladder W (s i) k) := built k G a

theorem Built.rooted (u : G.Built a) (p : G.Small d) (v : ∀ i, (a i).Fits (d i) (z i)) :
    G.Rooted a z := by
  induction k generalizing I with
  | zero =>
    refine ⟨u,p.floor.le ?_⟩
    intro i
    simpa only [area,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using (v i).top.1
  | succ k ih =>
    refine ⟨u.1,u.2.1.spread p (fun i => (v i).room),?_⟩
    intro J H f j h m
    exact ih (u.2.2 (j:=j) h m) (p.pull h) (fun i => (v _).child _)

theorem ladderArea (p : G.Small d) (v : ∀ i, (a i).Fits (d i) (z i)) :
    G.Bound (fun i => (s i).p.h) (fun i => z i^(2*k)) := by
  apply Bound.product p.floor
  intro i
  rw [Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two]
  exact Nat.le_trans (v i).top.1 (Nat.mul_le_mul_left _ (Nat.le_succ _))

end Planar.SCPU.Ctx
