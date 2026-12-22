module

public import RangeMode.AgRankScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe

def itemOrder (p : Meet.Shape) (s : Nat) (l : Items) (k : Nat) :=
  s*l.token k%2^(2*p.b)

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {s k j : I → Nat}

theorem LocalShape.modOrder (h : LocalShape e a p) :
    Know e (fun i => 2^(2*(p i).b)) :=
  h.pow (h.room.two.mul h.hashBits (h.logWord h.bL))
    (fun i => Nat.le_trans (h.bL i) (Nat.le_mul_of_pos_left _ (by decide)))

theorem Seeded.order (h : Seeded e a p s) (u : ItemData e a l) :
    Access e (fun i => (p i).m) (fun i => itemOrder (p i) (s i) (l i))
      (fun i => (a i).Z^7) := by
  constructor
  intro J g f k hf hk _
  have b := h.pull hf
  exact ((b.seed.eval _).mul ((u.pull hf).token hk) (b.square (fun i => by
    rw [Nat.pow_two]; exact Nat.mul_le_mul
      (Nat.le_trans (Nat.le_of_lt (b.valid _)) (seed_N _))
      (Nat.le_trans (Nat.le_of_lt (u.limit _ _)) (powerN _ (by decide)))))).mod
        (b.modOrder.eval _)

theorem Seeded.which (h : Seeded e a p s) (u : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i<(p i).m) :
    Eval e (fun i => (p i).which (s i) (l i).token (k i)) (fun i => (a i).Z^9) := by
  apply (h.order u).localRank h.toScalars h.m h.sizeM _ hk hi
  intro i j _
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (Nat.pow_le_pow_right (by decide) (h.bL i))

theorem Seeded.pos (h : Seeded e a p s) (u : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i<(p i).m) :
    Eval e (fun i => (p i).pos (s i) (l i).token (k i)) (fun i => (a i).Z^9) :=
  (h.which u hk hi).add ((h.hash u (Know.zero _) (fun _ => Nat.zero_le _) hk).raiseZ
    (by decide)) (h.nat (fun i => Nat.le_trans (Nat.le_of_lt (Meet.Shape.pos_lt (hi i) _ _))
      (Nat.le_trans (h.sizeP i) (ZN _))))

theorem Seeded.inv (h : Seeded e a p s) (u : ItemData e a l) (hj : Know e j) :
    Eval e (fun i => (l i).inv (p i) (s i) (j i)) (fun i => (a i).Z^11) := by
  refine (Access.argmax (t:=fun i => (a i).Z^9) ?_ h.room h.m
    (fun _ => Nat.pow_pos (by decide))).mono (fun i => LocalStep _ (h.sizeM i))
  constructor
  intro J g f k hf hk hi
  have b := h.pull hf
  exact (Test.eq b.room (b.pos (u.pull hf) hk hi) ((hj.pull hf).eval _)).bit

theorem Seeded.invPos (h : Seeded e a p s) (u : ItemData e a l) (hj : Know e j) :
    Eval e (fun i => (p i).pos (s i) (l i).token ((l i).inv (p i) (s i) (j i)))
      (fun i => (a i).Z^11) := by
  apply (h.inv u hj).letVal
  intro g hf hk
  exact ((h.pull hf).pos (u.pull hf) hk (fun i =>
    (Directory.champion_spec (show 0<(p i).m from Nat.pow_pos (by decide)) _).1)).raiseZ
      (by decide)

theorem Seeded.live (h : Seeded e a p s) (u : ItemData e a l) (hj : Know e j) :
    Test e (fun i => (l i).live (p i) (s i) (j i)) (fun i => (a i).Z^11) :=
  (Test.lt h.room (h.inv u hj) (u.length.raiseZ (by decide))).and
    (Test.eq h.room (h.invPos u hj) (hj.eval _))

end RangeMode.AG
