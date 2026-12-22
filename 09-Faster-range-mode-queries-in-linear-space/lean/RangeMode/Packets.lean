module

public import RangeMode.MaskCost
public import RangeMode.TensorWork

@[expose] public section

/-! A dense read-only image of additional words. Original coordinates
may be supplied by a virtual array with an explicit access charge. -/
namespace RangeMode.Packet.Base
open Tensor Thin

/-- The algebraic extension of the image before unused slots are cleared. -/
def extended (b : Base) (s : Nat) (x : VectorI) (cs : List Bool) : Mem :=
  if useCode s cs then run (b.storage true cs) x else fun _ => 0

/-- A fixed stride can exceed the number of outputs. The constructor
never needs the values of a virtual input outside its declared extent. -/
def write (b : Base) (s : Nat) (x : VectorI) (cs : List Bool) : Mem :=
  fun j => if j < dst (b.storage true cs) then b.extended s x cs j else 0

theorem write_agrees (b : Base) (s : Nat) (x : VectorI) (cs : List Bool) :
    Agrees (dst (b.storage true cs)) (b.write s x cs) (b.extended s x cs) :=
  fun _ hj => ite_eq_left hj

def image (b : Base) (s w : Nat) (x : VectorI) : List (List Bool) → Mem
  | [] => fun _ => 0
  | cs :: rest => append w (b.write s x cs) (b.image s w x rest)

def build (b : Base) (k s : Nat) (x : VectorI) :=
  b.image s (b.stride k s) x (masks k)

def request (b : Base) (us : List Nat) (s a : Nat) (raw mem : Mem)
    (cs : List Bool) : Work VectorI :=
  readAndRun (b.stages (useCode s cs) us cs) a (if useCode s cs then mem else raw)

/-- Each completed vector is added to the running output. Mask and
    local stride setup are charged per mask. -/
def walk (b : Base) (us : List Nat) (s w a : Nat) (raw : Mem) :
    List (List Bool) → Mem → Work VectorI
  | [], _ => ⟨fun _ => 0, 10 * b.Z^us.length⟩
  | cs :: rest, mem =>
    let t := b.request us s a raw mem cs
    let r := b.walk us s w a raw rest (view mem w)
    ⟨fun i => t.val i + r.val i,
      (t.time + 128*(us.length+1) + 16*b.Z^us.length) + r.time⟩

def query (b : Base) (us : List Nat) (s a : Nat) (raw mem : Mem) :=
  b.walk us s (b.stride us.length s) a raw (masks us.length) mem

theorem request_eq {b : Base} {g s : Nat} {us : List Nat} {cs : List Bool}
    {raw x mem : Mem} (p : b.p = g*b.r) (h : b.labels us) (e : cs.length = us.length)
    (hr : Agrees (b.raw^us.length) raw x)
    (hm : Agrees (b.stride us.length s) mem (b.write s x cs)) (a : Nat) :
    Agrees (b.Z^us.length) (b.request us s a raw mem cs).val (run (b.terms us cs) x) := by
  have hs := stages_sound h (useCode s cs) cs
  have em : Agrees (dst (prep (b.stages (useCode s cs) us cs)))
      (if useCode s cs then mem else raw) (run (prep (b.stages (useCode s cs) us cs)) x) := by
    rw [(b.stage_lists e _).1]
    cases he : useCode s cs with
    | false =>
      rw [b.storage_raw_dst,b.raw_is_input,e]
      exact hr
    | true =>
      simp only [ite_true]
      intro i hi
      rw [hm i (Nat.lt_of_lt_of_le hi (fits_stride p he e)),b.write_agrees _ _ _ i hi,
        extended,ite_eq_left he]
  have ht := readAndRun_eq hs em a
  rw [(b.stage_lists e _).2,(b.term_dims e).2] at ht
  exact ht

theorem walk_eq {b : Base} {g s : Nat} {us : List Nat} {l : List (List Bool)}
    {raw x mem : Mem} (p : b.p = g*b.r) (h : b.labels us)
    (he : ∀ cs ∈ l, cs.length = us.length)
    (hr : Agrees (b.raw^us.length) raw x)
    (hm : Agrees (l.length * b.stride us.length s) mem
      (b.image s (b.stride us.length s) x l)) (a : Nat) :
    Agrees (b.Z^us.length) (b.walk us s (b.stride us.length s) a raw l mem).val
      (fun i => sumL l fun cs => run (b.terms us cs) x i) := by
  induction l generalizing mem with
  | nil => exact fun _ _ => rfl
  | cons cs rest ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,image] at hm
    have ht := request_eq p h (he cs (by simp)) hr (left_part hm) a
    have hu := ih (fun c hc => he c (by simp [hc])) (right_part hm)
    intro i hi
    simp only [walk,sumL,ht i hi,hu i hi]

theorem query_eq {b : Base} {g s : Nat} {us : List Nat} {raw x mem : Mem}
    (p : b.p = g*b.r) (h : b.labels us) (hr : Agrees (b.raw^us.length) raw x)
    (hm : Agrees (b.space us.length s) mem (b.build us.length s x)) (a : Nat) :
    Agrees (b.Z^us.length) (b.query us s a raw mem).val (run (us.map b.target) x) := by
  rw [space,← num_masks,build] at hm
  have hw := walk_eq p h (fun _ hc => mask_len hc) hr hm a
  exact fun i hi => (hw i hi).trans (expansion h x hi)

theorem post_narrow {b : Base} (h : b.r ≤ b.p) (store : Bool) (us : List Nat)
    (cs : List Bool) : Narrow b.raw (post (b.stages store us cs)) := by
  induction us generalizing cs with
  | nil => simp [Narrow,post,stages]
  | cons u us ih =>
    cases cs with
    | nil => simp [Narrow,post,stages]
    | cons c cs => exact narrow_cons.mpr ⟨code_read_size h _ _ _,ih cs⟩

def localCharge (b : Base) (k a : Nat) := a + 64*(k+1) + 8 + 64*(b.raw+1)*k

theorem request_time {b : Base} {us : List Nat} {cs : List Bool} (h : b.r ≤ b.p)
    (e : cs.length = us.length) (s a : Nat) (raw mem : Mem) :
    (b.request us s a raw mem cs).time ≤ b.localCharge us.length a * b.volume us.length s := by
  apply Nat.le_trans (readAndRun_time (post_narrow h _ us cs) _ _)
  have el := b.stage_count e (useCode s cs)
  rw [post,List.length_map] at el
  rw [el]
  exact Nat.mul_le_mul_left _ (post_bound h e _)

def maskCost (b : Base) (k s a : Nat) :=
  b.localCharge k a * b.volume k s + 128*(k+1) + 16*b.Z^k

theorem walk_time {b : Base} {us : List Nat} {l : List (List Bool)}
    (h : b.r ≤ b.p) (he : ∀ cs ∈ l, cs.length = us.length)
    (s w a : Nat) (raw mem : Mem) :
    (b.walk us s w a raw l mem).time ≤
      l.length * b.maskCost us.length s a + 10*b.Z^us.length := by
  induction l generalizing mem with
  | nil => simp [walk]
  | cons cs l ih =>
    have ht := request_time h (he cs (by simp)) s a raw mem
    have hu := ih (fun c hc => he c (by simp [hc])) (view mem w)
    simp only [walk,maskCost,List.length_cons,Nat.succ_mul] at *
    omega

def time (b : Base) (k s a : Nat) := 2^k * b.maskCost k s a + 10*b.Z^k

theorem query_time {b : Base} (h : b.r ≤ b.p) (us : List Nat) (s a : Nat)
    (raw mem : Mem) : (b.query us s a raw mem).time ≤ b.time us.length s a := by
  rw [time,← num_masks]
  exact walk_time h (fun _ hc => mask_len hc) _ _ _ _ _

theorem volume_ge {b : Base} (h : b.r ≤ b.p) (k s : Nat) :
    b.Z^k ≤ b.volume k s :=
  Nat.le_trans (Nat.pow_le_pow_left (slice_ge h) k)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos b.hr))

theorem time_bound {b : Base} (h : b.r ≤ b.p) (k s a : Nat) :
    b.time k s a ≤ 2^k * ((b.localCharge k a + 128*(k+1) + 26) * b.volume k s) := by
  have hv := volume_ge h k s
  have hp := Nat.le_trans (Nat.pow_pos b.Z_pos) hv
  have hd : 10*b.Z^k ≤ 2^k * (10*b.volume k s) :=
    Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have he : b.maskCost k s a ≤ (b.localCharge k a + 128*(k+1) + 16) * b.volume k s := by
    rw [maskCost,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _)
      (Nat.mul_le_mul_left _ hv)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ he) hd)
  exact Nat.le_of_eq (by grind)

end RangeMode.Packet.Base
