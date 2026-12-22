module

public import RangeMode.AgPackets

@[expose] public section

namespace RangeMode.AG
open Thin Packet

theorem walk_sum (b : Base) (u : List Nat) (s w a : Nat) (x m : Mem) (l : List (List Bool))
    (z : Nat) : (b.walk u s w a x l m).val z =
    sumI l.length (fun j => (b.request u s a x (view m (j*w)) (l.getD j [])).val z) := by
  induction l generalizing m with
  | nil => rfl
  | cons y l ih =>
    have h0 : view m (0*w)=m := by funext i; simp [view]
    rw [List.length_cons,Run.Roots.sum_head,Base.walk]
    dsimp only
    rw [h0,ih]
    congr 1
    apply sumI_congr
    intro i _
    have he : view (view m w) (i*w)=view m ((i+1)*w) := by
      funext j; simp only [view,Nat.succ_mul]; congr 1; omega
    rw [he,List.getD_cons_succ]

theorem query_sum (b : Base) {u : List Nat} {k : Nat} (h : u.length=k)
    (s a : Nat) (x m : Mem) (z : Nat) :
    (b.query u s a x m).val z = sumI (2^k) (fun j => oneMask b u k s a x m j z) := by
  rw [Base.query,h,walk_sum,num_masks]
  rfl

def packetWords (b : Base) (k s : Nat) := 2^k*maskWords b k s
def packetTime (b : Base) (k s a : Nat) := steps (2^k) (maskTime b k s a)
def packetTape (w : Nat) (b : Base) (u : List Nat) (k s : Nat) (x m : Mem) :=
  grid (maskWords b k s) (maskTape w b u k s x m)

theorem mask_pos (b : Base) (k s : Nat) : 0<maskWords b k s :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos b.slice_pos) (Nat.pow_pos b.hr))

theorem packet_pos (b : Base) (k s : Nat) : 0<packetWords b k s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (mask_pos ..)

theorem packet_le (b : Base) (k s a : Nat) : packetWords b k s ≤ packetTime b k s a :=
  Nat.mul_le_mul_left _ (Nat.le_trans (render_le ..) (Nat.le_succ _))

variable {I : Type} {e : Env I} {u : I → List Nat} {k s j d l a : I → Nat}
  {b : Base} {m x : I → Mem}

theorem PacketSpec.maskWidth (h : PacketSpec e b u k s)
    (hw : Word e (fun i => packetWords b (k i) (s i))) :
    Know e (fun i => maskWords b (k i) (s i)) :=
  (h.K.add h.path.room.one h.kWord).mul h.vol (hw.le
    (fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

theorem PacketSpec.build (h : PacketSpec (e.showing l) b u k s)
    (hx : Values (e.showing l) (fun i => b.raw^k i) x a)
    (hm : Reader (e.showing l) m)
    (hw : Word e (fun i => packetWords b (k i) (s i)))
    (r : Region e l d (fun i => packetWords b (k i) (s i))) :
    Act e (fill e d (fun i => packetWords b (k i) (s i))
      (fun i => packetTape (e.a i).w b (u i) (k i) (s i) (x i) (m i)))
      (fun i => packetTime b (k i) (s i) (a i)) := by
  apply r.grid (v:=fun i => maskTape (e.a i).w b (u i) (k i) (s i) (x i) (m i))
    (t:=fun i => maskTime b (k i) (s i) (a i))
    (h.K.pow h.codes) (h.maskWidth hw) (fun _ => mask_pos ..)
  intro J g f j hf hj hl _ rr
  have hs := Mask.mk (h.pull hf) hj hl
  apply (hs.build (hx.pull hf) (hm.pull hf) rr).equal
  intro i
  unfold fill
  dsimp only [Function.comp_apply]
  rw [show g.a i=e.a (f i) from hf.same i]

theorem PacketSpec.read (h : PacketSpec e b u k s)
    (hw : Word e (fun i => packetWords b (k i) (s i)))
    (r : Buffer e d (fun i => packetWords b (k i) (s i))
      (fun i => packetTape (e.a i).w b (u i) (k i) (s i) (x i) (m i))) (a : I → Nat) :
    Values e (fun i => b.Z^k i)
      (fun i => (b.query (u i) (s i) (a i) (x i) (m i)).val) (fun i => 2^k i) := by
  constructor
  intro J g f z hf hz hl
  have ht : Values g (fun i => 2^k (f i)) (fun i j =>
      oneMask b (u (f i)) (k (f i)) (s (f i)) (a (f i)) (x (f i)) (m (f i)) j (z i))
      (fun _ => 0) := by
    constructor
    intro K v F j hF hj bl
    have hu := hf.trans hF
    have hs := Mask.mk (h.pull hu) hj bl
    have hb := Buffer.part (n:=fun i => 2^k (f (F i)))
      (v:=fun i => maskTape (e.a (f (F i))).w b (u (f (F i))) (k (f (F i))) (s (f (F i)))
         (x (f (F i))) (m (f (F i))))
      (r.pull hu) hj ((h.maskWidth hw).pull hu) bl (fun _ => mask_pos ..)
    have hc := hs.read (x:=fun i => x (f (F i))) (m:=fun i => m (f (F i)))
      (hb.congr (fun i => by rw [hu.same])) (fun i => a (f (F i)))
    exact hc.get (Refines.refl v) (hz.pull hF) (fun i => hl (F i))
  apply ((ht.sum (h.path.room.pull hf) ((h.K.pow h.codes).pull hf)).mono
    (s:=fun i => 2^k (f i)) (fun _ => by simp [Probe.total_const])).congr
  intro i
  exact (query_sum b (h.len (f i)) _ _ _ _ _).symm

end RangeMode.AG
