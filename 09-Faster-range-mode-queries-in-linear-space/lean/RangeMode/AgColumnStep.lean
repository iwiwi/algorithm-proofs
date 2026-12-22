module

public import RangeMode.AgSampleDot

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Digits

def dotWord (a : Band.Params) (X Y : Matrix) (k x : Nat) :=
  residue (bits a) (partialDot a X Y k x)

def dotTape (a : Band.Params) (X Y : Matrix) (k : Nat) : Mem :=
  fun x => (dotWord a X Y k x : Int)

theorem table_body (a : Band.Params) : a.H.table≤a.H.body :=
  Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..)

theorem body_thin (a : Band.Params) : a.H.body≤thinWork a :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp))
    (thin_body a (by decide : 1≤500))

theorem thin_table (a : Band.Params) : a.H.table≤thinWork a :=
  Nat.le_trans (table_body a) (body_thin a)

structure Column {I : Type} (e : Env I) (a : I → Band.Params) (X Y : I → Matrix)
    (k : I → Nat) : Prop extends PreparedTree e a where
  L : Cached e (fun i => sampleSpace (a i))
    (fun i => tileSamples (a i) (left (a i).H.m) (X i) (k i))
  R : Cached e (fun i => sampleSpace (a i))
    (fun i => tileSamples (a i) (right (a i).H.m) (Y i) (k i))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {X Y : I → Matrix} {k x s : I → Nat}

theorem Column.pull (c : Column e a X Y k) (hf : Refines e g f) :
    Column g (fun i => a (f i)) (fun i => X (f i)) (fun i => Y (f i)) (fun i => k (f i)) :=
  ⟨c.toPreparedTree.pull hf,c.L.pull hf,c.R.pull hf⟩

theorem Column.term (c : Column e a X Y k) (hi : ∀ i, x i<(a i).H.table)
    (r : Snap e (fun i => location (a i) (x i))) :
    RingKnow e (fun i => summand (a i) (X i) (Y i) (x i) (k i)) := by
  have hv i := location_valid (hi i)
  have hl := c.wide r.t (fun i => Nat.lt_succ_of_le (hv i).t)
  have hj := c.depth.sub r.t
  have hp i := Nat.lt_of_lt_of_le (hv i).code (by
    rw [(hv i).stride]; exact tileSpan_paths (a i) (Nat.sub_le ..))
  have hr := c.sample_read c.L hj r.code (r.off.div hl) (fun _ => Nat.sub_le ..)
    hp (fun i => (address_ok (hi i)).1)
  have hs := c.sample_read c.R hj r.code (r.off.mod hl) (fun _ => Nat.sub_le ..)
    hp (fun i => (address_ok (hi i)).2)
  exact hr.mul hs

theorem Column.value (c : Column e a X Y k) (hx : Know e x)
    (hi : ∀ i, x i<(a i).H.table) :
    RingEval e (fun i => summand (a i) (X i) (Y i) (x i) (k i)) (fun i => (a i).H.depth) := by
  let q := fun i => location (a i) (x i)
  have hh := (c.pull (e.more_refines 9 (fun i => (q i).regs))).term hi (Snap.fields e q)
  exact Tuple.bind (s:=fun _ => 0) (c.locate hx hi) hh

theorem Column.step (c : Column e a X Y k) (h : Cached e (fun i => (a i).H.table)
    (fun i => dotTape (a i) (X i) (Y i) (k i))) :
    Writes e (fun i => (a i).H.table)
      (fun i => dotTape (a i) (X i) (Y i) (k i+1)) (fun i => thinWork (a i)) s := by
  apply Writes.mono (Writes.nat (r:=fun i => dotWord (a i) (X i) (Y i) (k i+1))
    (t:=fun i => (a i).H.depth) c.table _) (fun i =>
      Nat.le_trans (Nat.mul_le_mul (table_body _) (order_Z _)) (by
        have hu := thin_body (a i) (by decide : 1≤500)
        rwa [Nat.pow_one] at hu))
  constructor
  intro J g f x hf hx hi
  have b := c.pull hf
  have ht := Cached.at (r:=fun i => dotWord (a (f i)) (X (f i)) (Y (f i)) (k (f i)))
    (h.pull hf) hx hi
  have hp : RingKnow g (fun i => partialDot (a (f i)) (X (f i)) (Y (f i)) (k (f i)) (x i)) :=
    ht.congr (fun i => by rw [b.width]; rfl)
  apply Eval.congr ((hp.eval _).add (b.value hx hi))
  intro i; rw [b.width]; rfl

theorem PreparedTree.step (h : PreparedTree e a) (hk : Know e k)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hy : Entries e (fun i => (a i).Q) (fun i => (a i).d) Y)
    (hp : Cached e (fun i => (a i).H.table) (fun i => dotTape (a i) (X i) (Y i) (k i))) :
    Writes e (fun i => (a i).H.table) (fun i => dotTape (a i) (X i) (Y i) (k i+1))
      (fun i => thinWork (a i)) (fun i => 6*(a i).W) := by
  obtain ⟨b,hb⟩ := h.fixed
  have hu i : sampleSpace (a i)≤(a i).W := Nat.le_trans (sample_space _) (thin_W _)
  have hv i := Wp (a i)
  have l := h.fillTile (s:=fun _ => 0) (fun _ => left_tile _)
    ⟨left b.m,fun i => by change left (a i).c.m=_; rw [hb]⟩ hx hk
  have r := h.fillTile (s:=fun _ => 0) (fun _ => right_tile _)
    ⟨right b.m,fun i => by change right (a i).c.m=_; rw [hb]⟩ hy hk
  apply l.usingTable (b:=fun i => 3*(a i).W) (fun i => by have := hu i; omega)
    (fun i => by have := hu i; have := hv i; omega)
    (fun _ => sample_space _) (fun _ => thin_table _)
  intro J g f hf hl
  apply (r.pull hf).usingTable (b:=fun _ => 0)
    (fun i => by have := hu (f i); omega)
    (fun i => by have := hu (f i); have := hv (f i); omega)
    (fun _ => sample_space _) (fun _ => thin_table _)
  intro K d m hm hr
  exact Column.step ⟨h.pull (hf.trans hm),hl.pull hm,hr⟩ (hp.pull (hf.trans hm))

end RangeMode.AG
