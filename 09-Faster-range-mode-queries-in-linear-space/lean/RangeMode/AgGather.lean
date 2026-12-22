module

public import RangeMode.AgTensor

@[expose] public section

namespace RangeMode.AG

open Tensor Thin Digits

def wire (s : List Stage) (i x : Nat) :=
  address (s.drop i) (x%src (post (s.drop i)))

def selectDigit (s : List Stage) (i x : Nat) :=
  x%src (post (s.drop i))/src (post (s.drop (i+1)))

theorem wire_zero (s : List Stage) (x : Nat) : wire s s.length x=0 := by
  simp [wire,post,src,address,Nat.mod_one]

theorem wire_full {s : List Stage} {x : Nat} (hx : x<src (post s)) :
    wire s 0 x=address s x := by rw [wire,List.drop_zero,Nat.mod_eq_of_lt hx]

theorem wire_more {s : List Stage} {i : Nat} (hi : i<s.length) (x : Nat) :
    wire s i x = pair (dst (prep (s.drop (i+1))))
      (s[i].take (selectDigit s i x)) (wire s (i+1) x) := by
  unfold wire selectDigit
  rw [List.drop_eq_getElem_cons hi,address]
  simp only [post,List.map_cons,src,Nat.mod_mod_of_dvd x (Nat.dvd_mul_left _ _)]

theorem sound_drop {s : List Stage} (h : Sound s) (j : Nat) : Sound (s.drop j) :=
  fun _ ha => h _ (List.mem_of_mem_drop ha)

theorem select_lt {s : List Stage} {i : Nat} (h : Sound s) (hi : i<s.length) (x : Nat) :
    selectDigit s i x < s[i].post.src := by
  have ht := (good_sizes (sound_parts (sound_drop h (i+1))).2.1).1
  unfold selectDigit
  rw [Nat.div_lt_iff_lt_mul ht,List.drop_eq_getElem_cons hi]
  exact Nat.mod_lt _ (Nat.mul_pos (h _ (List.getElem_mem _)).dec.1 ht)

theorem wire_lt {s : List Stage} (h : Sound s) (i x : Nat) :
    wire s i x < dst (prep (s.drop i)) :=
  address_lt (sound_drop h i)
    (Nat.mod_lt _ (good_sizes (sound_parts (sound_drop h i)).2.1).1)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {t n x j d r V l : I → Nat} {S : I → List Stage} {P : Nat} {v : I → VectorI}

structure Stages (e : Env I) (S : I → List Stage) (P : Nat) (t : I → Nat) : Prop where
  list : Series e S t
  good : ∀ i, Sound (S i)
  small : ∀ i, Narrow P (post (S i))
  width : Word e (fun i => src (post (S i)))
  stored : Word e (fun i => dst (prep (S i)))
  length : Word e (fun i => (S i).length+1)

theorem Stages.pull (h : Stages e S P t) (hf : Refines e g f) :
    Stages g (fun i => S (f i)) P (fun i => t (f i)) :=
  ⟨h.list.pull hf,fun _ => h.good _,fun _ => h.small _,h.width.pull hf,h.stored.pull hf,
    h.length.pull hf⟩

theorem Stages.axes (h : Stages e S P t) :
    Axes e (fun i => post (S i)) P t :=
  ⟨h.list.map Stage.post,fun i => (sound_parts (h.good i)).2.1,h.small,h.width,
    h.length.le (fun i => by simp [post])⟩

theorem Stages.readSize (h : Stages e S P t) (hj : Know e j) (hl : ∀ i, j i≤(S i).length) :
    Eval e (fun i => src (post ((S i).drop (j i)))) (fun i => turn (post (S i)) (t i)) := by
  have hp := h.axes
  have hx := hp.list.input hp.good hp.width hj (fun i => by simpa [post] using hl i)
  exact (hx.mono (fun _ => turn_steps ..)).congr (fun i => by simp [post,List.map_drop])

theorem Stages.writeSize (h : Stages e S P t) (hj : Know e j) (hl : ∀ i, j i≤(S i).length) :
    Eval e (fun i => dst (prep ((S i).drop (j i)))) (fun i => turn (post (S i)) (t i)) := by
  have hx := (h.list.map Stage.prep).output (fun i => (sound_parts (h.good i)).1)
    h.stored hj (fun i => by simpa [prep] using hl i)
  exact (hx.mono (fun i => by simp [turn,post,steps,Nat.succ_mul])).congr
    (fun i => by simp [prep,List.map_drop])

theorem Stages.wireWord (h : Stages e S P t) (j x : I → Nat) :
    Word e (fun i => wire (S i) (j i) (x i)) := by
  intro i
  have hd := dst_drop (sound_parts (h.good i)).1 (j i)
  rw [← List.map_drop] at hd
  exact Nat.lt_trans (wire_lt (h.good i) _ _) (Nat.lt_of_le_of_lt hd (h.stored i))

theorem Stages.next (h : Stages e S P t) (hj : Know e j) (hl : ∀ i, j i<(S i).length)
    (hx : Know e x) (hk : Know e (fun i => wire (S i) (j i+1) (x i))) :
    Eval e (fun i => wire (S i) (j i) (x i)) (fun i => turn (post (S i)) (t i)) := by
  have hj' := hj.add h.list.room.one (h.length.le (fun i => Nat.le_succ_of_le (hl i)))
  have hd := h.writeSize hj' hl
  have ha := h.readSize hj (fun i => Nat.le_of_lt (hl i))
  have hb := h.readSize hj' hl
  have hu : Eval e (fun i => selectDigit (S i) (j i) (x i)) (fun i => turn (post (S i)) (t i)) :=
    ((hx.eval _).mod ha).div hb
  have hv := hu.switch h.list.room (P:=P) (fun i =>
    Nat.lt_of_lt_of_le (select_lt (h.good i) (hl i) _)
      (h.small i _ (List.mem_map_of_mem (f:=Stage.post) (List.getElem_mem (hl i)))).2)
  have hc := (h.list.entry (Refines.refl e) hj hl).mono
    (z:=fun i => turn (post (S i)) (t i)) (fun _ => turn_ge ..)
  have hw : Word e (fun i => pair (dst (prep ((S i).drop (j i+1))))
      (((S i)[j i]'(hl i)).take (selectDigit (S i) (j i) (x i))) (wire (S i) (j i+1) (x i))) := by
    intro i; dsimp only; rw [←wire_more (hl i)]; exact h.wireWord j x i
  have hf := (hc.zip hv Stage.take).nat (hw.le (fun i =>
    Nat.le_trans (Nat.le_mul_of_pos_right _
      (good_sizes (sound_parts (sound_drop (h.good i) (j i+1))).1).2) (Nat.le_add_right ..)))
  exact (hf.pair (hk.eval _) hd hw).congr (fun i => (wire_more (hl i) _).symm)

def wireTime (s : List Stage) (t : Nat) := steps s.length (turn (post s) t)

theorem Stages.wire (h : Stages e S P t) (hx : Know e x)
    (hl : ∀ i, x i<src (post (S i))) :
    Eval e (fun i => address (S i) (x i)) (fun i => wireTime (S i) (t i)) := by
  let a := fun i j => AG.wire (S i) ((S i).length-j) (x i)
  have hn : Know e (fun i => a i 0) := (Know.zero _).congr (fun i => (wire_zero _ _).symm)
  apply Eval.congr (x:=fun i => a i (S i).length)
  · apply sweep (a:=a) (t:=fun i => turn (post (S i)) (t i)) h.list.room h.list.length hn
    intro J g f j hf hj hl hprev
    let k := fun i => (S (f i)).length-(j i+1)
    have hk : Know g k := ((h.list.length.pull hf).sub hj).sub (h.list.room.pull hf).one
      |>.congr (fun i => by simp [k,Nat.sub_sub])
    apply (h.pull hf).next hk (fun i => by have := hl i; unfold k; omega) (hx.pull hf)
    apply hprev.congr
    intro i
    unfold a k; rw [show (S (f i)).length-(j i+1)+1=(S (f i)).length-j i by
      have := hl i; omega]
  intro i
  unfold a; rw [Nat.sub_self]; exact wire_full (hl i)

theorem Stages.gather (h : Stages e S P t)
    (hv : Values e (fun i => dst (prep (S i))) v n) :
    Values e (fun i => src (post (S i))) (fun i => Tensor.gather (S i) (v i))
      (fun i => wireTime (S i) (t i)+n i) := by
  constructor
  intro J g f j hf hj hl
  apply ((hv.pull hf).mono (y:=fun i => wireTime (S (f i)) (t (f i))+n (f i))
    (fun _ => Nat.le_add_left ..)).atIndex
  · exact ((h.pull hf).wire hj hl).mono (fun _ => Nat.le_add_right ..)
  exact fun i => address_lt (h.good _) (hl i)

end RangeMode.AG
