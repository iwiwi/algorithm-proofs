module
public import Planar.SAssembly

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece Credit

variable {I : Type} {G : Ctx I} {z x y : I → Nat} {k l W : Nat}

theorem UnitSize.trim (v : G.UnitSize z) (p : G.Bound x (fun i => z i^k)) :
    ∃ e, ∀ i, x i ≤ G.scale e i * z i^k := by
  obtain ⟨e,h⟩ := p
  refine ⟨e+1,fun i => Nat.le_trans (h i) ?_⟩
  rw [←G.scale_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have w : 2 ≤ G.scale 1 i := by simpa [scale] using G.log_pos i
  have r := Nat.mul_le_mul_right (z i^k) w
  have := Nat.pow_pos (v.pos i) (n:=k)
  dsimp only;omega

theorem UnitSize.mul (v : G.UnitSize z) (a : G.Bound x (fun i => z i^k))
    (b : G.Bound y (fun i => z i^l)) :
    G.Bound (fun i => x i*y i) (fun i => z i^(k+l)) := by
  obtain ⟨e,q⟩ := v.trim a
  obtain ⟨f,r⟩ := v.trim b
  refine ⟨e+f,fun i => Nat.le_trans (Nat.mul_le_mul (q i) (r i)) ?_⟩
  rw [Nat.mul_mul_mul_comm,G.scale_add,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem UnitSize.inc (_v : G.UnitSize z) (k) :
    G.Bound (fun i => z i^k+1) (fun i => z i^k) :=
  Bound.double _ (by intro i;omega)

variable {s : I → Site} {q : ∀ i, Branch (s i)}
    {a : ∀ i, Ladder W (s i) (k+1)} {w : ∀ i, (s i).Weight}

theorem Rooted.link (u : G.Rooted a z) (d : G.UnitSize z)
    (p : ∀ i, (s i).legal (w i)) (x : G.Contents (s:=s) (fun i => (a i).branch) (fun i => (a i).kids) w) :
    G.Assembly W (fun i => (a i).branch) w (fun i => z i^(k+2)) := by
  refine ⟨u.scene,u.branch.links,p,?_⟩
  intro J H f j l n
  have b := (u.child (j:=j) l n).serve (s:=fun i : J => (a (f i)).branch.sub W (j i)) (d.pull l)
    (w:=fun i : J => (a (f i)).branch.price (w (f i)) (j i))
    (fun i : J => (a (f i)).branch.legal W (p (f i)) (j i)) ((x.pull l).read (j:=j) n)
  exact b.weaken (Bound.le _ (fun i => d.le _ _ (by omega) (f i)))

theorem Spread.table (u : G.Spread q z k) (d : G.UnitSize z)
    (p : G.Assembly W q w (fun i => z i^(k+2))) :
    G.Paid (fun i => ((s i).large W (w i)).fullTable) (fun i => z i^(2*(k+1)+1)) := by
  apply (p.matrix (u.cost d) (d.count.pow _)).weaken
  rw [show 2*(k+1)+1 = k+2+(k+1) by omega]
  exact d.mul (d.inc _) u.marks

theorem Spread.child_charge (u : G.Spread q z k) (d : G.UnitSize z) :
    G.Bound (fun i => (q i).C.len + Credit.total (fun _ => z i^(2*k+1)) (q i).children)
      (fun i => z i^(2*(k+1)+1)) := by
  have h := d.mul (d.inc (2*k+1)) u.cells
  rw [show 2*(k+1)+1 = 2*k+1+2 by omega]
  apply h.shrink
  intro i
  rw [total_const,(q i).length,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact Nat.le_refl _

theorem Rooted.build {a : ∀ i, Ladder W (s i) k} (u : G.Rooted a z)
    (d : G.UnitSize z) (p : G.Tariffs (s:=s) w) :
    G.Paid (fun i => (a i).store (w i)) (fun i => z i^(2*k+1)) := by
  induction k generalizing I with
  | zero =>
    exact (((p.pack u.scene).quick u.2).paid _).same (fun i => ((a i).start _).symm)
  | succ k ih =>
    let B := fun i => (a i).branch
    let T := fun i => (a i).kids
    have r : G.Paid (fun i => (B i).childrenAt (T i) (w i))
        (fun i => z i^(2*(k+1)+1)) := by
      apply Paid.weaken _ (u.branch.child_charge d)
      apply u.branch.links.build w T (fun i _ => z i^(2*k+1))
      let U := Item (A:=fun i => (B i).C.I) (fun i => (B i).children)
      have y := u.branch.links.children
      have v := y.access
      have c := u.child (j:=fun i : U => i.x) v y.code
      have t := (u.branch.links.pull v).sub (j:=fun i : U => i.x)
        (u.scene.pull v) (p.pull v) y.code
      exact ih c (d.pull v) t
    apply r.bind
    let H := G.extend (fun i => (B i).childrenAt (T i) (w i))
    have v : Access G H id := (Access.refl G).ext
    have h := (u.pull v).link (w:=w) (d.pull v) p.cost H.here.right
    exact (((u.pull v).branch.table (d.pull v) h).pair
      (H.here.right.paid _)).same (fun i => ((a i).step _).symm)

end Planar.SCPU.Ctx
