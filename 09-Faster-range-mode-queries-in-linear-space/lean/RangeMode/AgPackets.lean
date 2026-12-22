module

public import RangeMode.AgLabels

@[expose] public section

namespace RangeMode.AG
open Tensor Thin Packet

def workList (b : Base) (u : List Nat) (s : Nat) (c : List Bool) :=
  b.stages (useCode s c) u c

def choice (s : Nat) (c : List Bool) (x m : Mem) := if useCode s c then m else x

theorem stored_input {b : Base} {u : List Nat} {c : List Bool} {g : Nat}
    (p : b.p=g*b.r) (he : c.length=u.length) (s : Nat) :
    dst (prep (workList b u s c)) ≤ b.raw^u.length := by
  rw [workList,(b.stage_lists he _).1]
  cases hh : useCode s c
  · rw [Base.storage_raw_dst,he]; exact Nat.le_refl _
  exact Nat.le_trans (Base.fits_stride p hh he) (Nat.div_le_self _ _)

theorem raw_input (b : Base) {u : List Nat} {c : List Bool} {s : Nat}
    (he : c.length=u.length) (h : useCode s c=false) :
    dst (prep (workList b u s c))=b.raw^u.length := by
  rw [workList,(b.stage_lists he _).1,h,Base.storage_raw_dst,he]

theorem request_dim (b : Base) {u : List Nat} {c : List Bool}
    (hu : b.labels u) (he : c.length=u.length) (s : Nat) :
    dst (post (workList b u s c))=b.Z^u.length := by
  rw [workList,(sound_dims (Base.stages_sound hu _ _)).2,(b.stage_lists he _).2,
    (b.term_dims he).2]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {u : I → List Nat} {k s j d l a : I → Nat} {b : Base} {m x : I → Mem}

structure PacketSpec (e : Env I) (b : Base) (u : I → List Nat) (k s : I → Nat) : Prop where
  split : ∃ g, b.p=g*b.r
  labels : ∀ i, b.labels (u i)
  len : ∀ i, (u i).length=k i
  path : Series e u k
  thresh : Know e s
  stride : Know e (fun i => b.stride (k i) (s i))
  vol : Know e (fun i => b.volume (k i) (s i))
  rawWord : Word e (fun i => b.raw^k i)
  volumeWord : Word e (fun i => b.volume (k i) (s i))
  codes : Word e (fun i => 2^k i)

theorem PacketSpec.pull (h : PacketSpec e b u k s) (hf : Refines e g f) :
    PacketSpec g b (fun i => u (f i)) (fun i => k (f i)) (fun i => s (f i)) :=
  ⟨h.split,fun _ => h.labels _,fun _ => h.len _,h.path.pull hf,h.thresh.pull hf,
    h.stride.pull hf,h.vol.pull hf,h.rawWord.pull hf,h.volumeWord.pull hf,h.codes.pull hf⟩

theorem PacketSpec.narrow (h : PacketSpec e b u k s) : b.r≤b.p := by
  obtain ⟨g,hg⟩ := h.split
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Base.factor_pos hg)) (Nat.le_of_eq hg.symm)

theorem PacketSpec.K (h : PacketSpec e b u k s) : Know e k := h.path.length.congr h.len

theorem PacketSpec.kWord (h : PacketSpec e b u k s) : Word e (fun i => k i+1) :=
  h.codes.le (fun _ => Nat.lt_two_pow_self)

structure Mask (e : Env I) (b : Base) (u : I → List Nat) (k s j : I → Nat) : Prop
    extends PacketSpec e b u k s where
  idx : Know e j
  lt : ∀ i, j i<2^k i

theorem Mask.pull (h : Mask e b u k s j) (hf : Refines e g f) :
    Mask g b (fun i => u (f i)) (fun i => k (f i)) (fun i => s (f i)) (fun i => j (f i)) :=
  ⟨h.toPacketSpec.pull hf,h.idx.pull hf,fun _ => h.lt _⟩

theorem Mask.bits (h : Mask e b u k s j) :
    Series e (fun i => maskAt (k i) (j i)) (fun _ => 0) :=
  mask_series h.K h.idx h.path.room h.lt h.codes

theorem Mask.test (h : Mask e b u k s j) :
    Switch e (fun i => useCode (s i) (maskAt (k i) (j i))) k := by
  have hw := h.bits.count (h.kWord.le (fun i => by rw [mask_length (h.lt i)]; omega))
  exact (h.thresh.eval k).test (hw.mono (fun i => Nat.le_of_eq (mask_length (h.lt _)))) h.path.room

theorem Mask.equal (h : Mask e b u k s j) (i : I) :
    (maskAt (k i) (j i)).length=(u i).length := (mask_length (h.lt _)).trans (h.len i).symm

def taskList (b : Base) (u : List Nat) (k s j : Nat) := workList b u s (maskAt k j)

theorem Mask.size (h : Mask e b u k s j) (i : I) :
    (taskList b (u i) (k i) (s i) (j i)).length=k i := by
  simp only [taskList,workList,Base.stages,List.length_zipWith,h.equal,h.len,Nat.min_self]

theorem Mask.bound (h : Mask e b u k s j) (i : I) :
    src (post (taskList b (u i) (k i) (s i) (j i)))≤b.volume (k i) (s i) :=
  Nat.le_trans (Base.post_bound h.narrow (h.equal i) (s i)) (Nat.le_of_eq (by rw [h.len]))

theorem Mask.stages (h : Mask e b u k s j) :
    Stages e (fun i => taskList b (u i) (k i) (s i) (j i)) b.raw k := by
  obtain ⟨g,hg⟩ := h.split
  exact ⟨h.path.combine (h.bits.mono (fun _ => Nat.zero_le _)) h.test b.stage h.equal,
    fun i => Base.stages_sound (h.labels i) _ _,fun _ => Base.post_narrow h.narrow _ _ _,
    h.volumeWord.le h.bound,
    h.rawWord.le (fun i => Nat.le_trans (stored_input hg (h.equal i) _)
      (Nat.le_of_eq (by rw [h.len]))),
    h.kWord.le (fun i => by simp only [h.size,Nat.le_refl])⟩

theorem Mask.input (h : Mask e b u k s j) (hx : Values e (fun i => b.raw^k i) x a)
    (hm : Reader e m) :
    Values e (fun i => dst (prep (taskList b (u i) (k i) (s i) (j i))))
      (fun i => choice (s i) (maskAt (k i) (j i)) (x i) (m i)) (fun i => k i+a i) := by
  constructor
  intro J g f z hf hz hl
  apply h.test.cases hf (fun _ => Nat.le_add_right ..)
  intro K v F hF d hd
  have hu := hf.trans hF
  have hz' := hz.pull hF
  cases d with
  | true =>
    apply Eval.congr ((hm.get hu hz').residue.eval _)
    intro i
    dsimp only [choice]; rw [hF.same,hd i,ite_eq_left rfl]
  | false =>
    have hw (i) : z (F i)<b.raw^k (f (F i)) := by
      have hh := hl (F i)
      rw [taskList,raw_input _ (h.equal _) (hd i),h.len] at hh
      exact hh
    apply Eval.congr ((hx.get hu hz' hw).mono (s:=fun i => k (f (F i))+a (f (F i)))
      (fun _ => Nat.le_add_left ..))
    intro i
    dsimp only [choice]; rw [hF.same,hd i,ite_eq_right (by decide : ¬ false=true)]

def nearby (b : Base) (k s j : Nat) (m : Mem) := Thin.view m (j*b.stride k s)

def renderInput (b : Base) (k s j : Nat) (x m : Mem) :=
  choice s (maskAt k j) x (nearby b k s j m)

def maskTape (w : Nat) (b : Base) (u : List Nat) (k s : Nat) (x m : Mem) (j : Nat) :=
  render w (b.volume k s) (taskList b u k s j) (renderInput b k s j x m)

def maskWords (b : Base) (k s : Nat) := renderWords k (b.volume k s)
def maskTime (b : Base) (k s a : Nat) := renderCost k (b.volume k s) k (k+a)

theorem Mask.build (h : Mask (e.showing l) b u k s j)
    (hx : Values (e.showing l) (fun i => b.raw^k i) x a)
    (hm : Reader (e.showing l) m)
    (r : Region e l d (fun i => maskWords b (k i) (s i))) :
    Act e (fill e d (fun i => maskWords b (k i) (s i))
      (fun i => maskTape (e.a i).w b (u i) (k i) (s i) (x i) (m i) (j i)))
      (fun i => maskTime b (k i) (s i) (a i)) := by
  have hs := hm.move (h.idx.capProduct h.stride h.path.room)
  exact r.render h.stages h.vol h.size h.bound (h.input hx hs)

def oneMask (b : Base) (u : List Nat) (k s a : Nat) (x m : Mem) (j : Nat) :=
  (b.request u s a x (nearby b k s j m) (maskAt k j)).val

theorem Mask.read (h : Mask e b u k s j)
    (r : Buffer e d (fun i => maskWords b (k i) (s i))
      (fun i => maskTape (e.a i).w b (u i) (k i) (s i) (x i) (m i) (j i)))
    (a : I → Nat) :
    Values e (fun i => b.Z^k i)
      (fun i => oneMask b (u i) (k i) (s i) (a i) (x i) (m i) (j i)) (fun _ => 0) := by
  apply (r.render (k:=k) (v:=fun i => renderInput b (k i) (s i) (j i) (x i) (m i))
    h.stages h.vol h.size h.bound a).resize
  intro i
  rw [taskList,request_dim _ (h.labels _) (h.equal _),h.len]

end RangeMode.AG
