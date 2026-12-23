module

public import Inv.Bill

@[expose] public section
namespace Inv.RAM
open E

def packetLen : E := reg 2 - (reg 2 - (reg 15 - reg 19 * reg 2))

def packetAddr : E := reg 14 * reg 6 + (read 4 (reg 19) + pow2 (reg 2 * packetLen))

def packetCode : Code := .bind 25 packetAddr outputCode

def packets : E := reg 15 / reg 2 + 1

variable {q : Scale} {m v u : Heap} {r : Tape} {a t c base k : Nat}
  {xs : List Nat}

theorem RowArgs.sizeEval (h : RowArgs q a base c r) (ar : Area q base c) :
    Eval q.w q.s r m (reg 15) (2*c) := .regEq h.size (q.small ar.length)

theorem RowArgs.countEval (h : RowArgs q a base c r) (ar : Area q base c) :
    Eval q.w q.s r m packets (2*c/q.L+1) := by
  apply Eval.add ((h.sizeEval ar).div h.el q.lpos) (.one (q:=q))
  have := Nat.div_le_self (2*c) q.L
  have := ar.length
  have := q.npos
  exact q.linear (by omega)

theorem packetRange (h : k < 2*c/q.L+1) : k*q.L ≤ 2*c :=
  (Nat.le_div_iff_mul_le q.lpos).mp (by omega)

theorem evalPacket (args : RowArgs q a base c r) (ar : Area q base c)
    (ha : a < q.R) (rk : r 19 = k) (hk : k*q.L ≤ 2*c)
    (hl : xs.length = 2*c) (hd : Digits q.R xs) (h : Holds q.R q.L (m 4) 0 xs) :
    Eval q.w q.s r m packetAddr (a*q.T + tag q.R (packet q.L xs k)) := by
  let ys := packet q.L xs k
  have dyl : ys.length ≤ q.L := packet_le _ _ _
  have dy : Digits q.R ys := (hd.drop _).take _
  have ht : tag q.R ys < q.T := dy.tag_lt q.rp dyl
  have hi := small_cell ha ht
  have hku := Nat.le_mul_of_pos_right k q.lpos
  have hc := ar.read
  have hn := ar.length
  have ek : Eval q.w q.s r m (reg 19) k := .regEq rk (q.small (by omega))
  have el : Eval q.w q.s r m packetLen ys.length := by
    apply Eval.change (args.el.sub (args.el.sub ((args.sizeEval ar).sub
      (ek.mul args.el (q.small (by omega))))))
    rw [show ys = packet q.L xs k by rfl, packet_length, hl]
    omega
  have hp := dy.pack_bound q.rpos dyl
  have hread : m 4 k = pack q.R ys := by simpa [ys] using h k (by omega)
  have er := ek.load (by omega) hread (q.small (Nat.le_trans (Nat.le_of_lt hp) q.dn))
  have ea : Eval q.w q.s r m (reg 14) a :=
    .regEq args.threshold (q.small (Nat.le_trans (Nat.le_of_lt ha) q.rn))
  have hz : Eval q.w q.s r m (read 4 (reg 19) + pow2 (reg 2 * packetLen)) (tag q.R ys) :=
    er.add (args.epow el dyl) (q.addr (show tag q.R ys < q.s by omega))
  exact (ea.mul args.et (q.addr (by omega))).add hz (q.addr hi)

/-- A prefix of the input packets has been partitioned and charged. -/
structure Processed (q : Scale) (a base c t : Nat) (m : Heap) (xs : List Nat)
    (k : Nat) (u : Heap) : Prop extends Stable q m u where
  region : Region m u base (base+8*c)
  copy : Holds q.R q.L (u 4) 0 xs
  split : Splitting q a base c t u (xs.take (k*q.L))

theorem runPacket (args : RowArgs q a base c r) (ar : Area q base c)
    (ha : a < q.R) (rk : r 19 = k) (hk : k*q.L ≤ 2*c)
    (hl : xs.length = 2*c) (hp : Portion q a c xs) (ht : t ≤ q.N*q.N)
    (h : Processed q a base c t m xs k u) :
    ∃ v, Run q.w q.s packetCode r u v 170 ∧ Processed q a base c t m xs (k+1) v := by
  let ys := packet q.L xs k
  have dyl : ys.length ≤ q.L := packet_le _ _ _
  have dy : Digits q.R ys := (hp.digits.drop _).take _
  have he := evalPacket args ar ha rk hk hl hp.digits h.copy
  have ho := runOutput (args.extendAt 25 (a*q.T+tag q.R ys) (by decide)) ar
    (hp.take _) dy dyl h.split ht (small_cell ha (dy.tag_lt q.rp dyl)) put_eq
    (h.table.read ha dy dyl)
  refine ⟨_,(Run.bind he ho).more (by decide),⟨⟨?_,addPacket_table h.table⟩,
    h.region.trans (addPacket_region ar (hp.take _)),?_,?_⟩⟩
  · simp +decide [h.input]
  · simp +decide [h.copy]
  · rw [packet_step]
    exact addPacket_correct ar (hp.take _) dy dyl (by rw [← packet_step]; exact hp.take _) h.split

theorem runPackets (args : RowArgs q a base c r) (ar : Area q base c)
    (ha : a < q.R) (hl : xs.length = 2*c) (hp : Portion q a c xs) (ht : t ≤ q.N*q.N)
    (h : Processed q a base c t m xs 0 u) :
    ∃ v, Run q.w q.s (.repeat 19 packets packetCode) r u v (180*(2*c/q.L+1)) ∧
      Stable q m v ∧ Region m v base (base+8*c) ∧ Splitting q a base c t v xs := by
  have step := fun (k : Nat) (hk : k < 2*c/q.L+1) (v : Heap)
    (hv : Processed q a base c t m xs k v) =>
    runPacket (args.extendAt 19 k (by decide)) ar ha put_eq (packetRange hk) hl hp ht hv
  obtain ⟨v,hv,hf⟩ := Run.loopState (i:=19) (t:=180*(2*c/q.L+1))
    (Processed q a base c t m xs) 170 (args.countEval ar) h step
    (by change 5 + 2 + 2*(2*c/q.L+1) + (2*c/q.L+1)*170 ≤ 180*(2*c/q.L+1); generalize 2*c/q.L = y; omega)
  have hend : 2*c < (2*c/q.L+1)*q.L := (Nat.div_lt_iff_lt_mul q.lpos).mp (by omega)
  have hf' := hf.split
  rw [List.take_of_length_le (by omega)] at hf'
  exact ⟨v,hv,hf.toStable,hf.region,hf'⟩

end Inv.RAM
