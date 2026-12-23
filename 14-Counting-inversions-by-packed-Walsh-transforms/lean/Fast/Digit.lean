module

public import Fast.Post

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def digitCode : Code :=
  .bind 33 (lookup2 20 (.reg 41) (.reg 32)) <|
  .bind 34 (lookup2 19 (.reg 41) (.reg 32)) <|
  .bind 35 (.read 2 (.reg 32)) <|
  .bind 36 (E.reg 28+4*(E.reg 32*E.reg 31)) <|
  move ▷ post

structure ScanArgs (q : Modulus) (base c k b : ℕ) (xs ys : List ℕ) (r : Tape) : Prop where
  parent : r 28=base
  cap : r 31=c
  digits : r 26=k
  tags : r 41=enc q.h (classify b ys)
  size : r 39=xs.length

structure Job (a : Inv.Scale) (q : Modulus) (base c k b : ℕ) (xs ys : List ℕ) : Prop where
  zone : Zone a base c k
  small : k ≤ q.s
  radix : 0 < b
  digit : b ≤ q.R
  length : ys.length=q.M
  old : xs.length ≤ a.N
  valid : Digits k (classify b ys)
  fit : ∀ i, i<k → (bucket (xs++ys) b i).length ≤ c

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b : ℕ} {xs ys : List ℕ}

theorem Job.prev (g : Job a q base c k b xs ys) (hi : i < k) :
    (bucket xs b i).length ≤ c := by
  have := g.fit i hi
  rw [bucket_append,List.length_append] at this
  omega

theorem Job.value (g : Job a q base c k b xs ys) : Digits q.s (classify b ys) :=
  class_mono g.small g.valid

theorem Job.tag (g : Job a q base c k b xs ys) : enc q.h (classify b ys) < q.U :=
  Slice.tagSize (q:=q.toSlice) g.length g.value

theorem Job.validOut (g : Job a q base c k b xs ys) :
    Digits q.R (prior b ys q.s) :=
  route_digits (fun _ => (Nat.mod_lt _ g.radix).trans_le g.digit) _ _ _

theorem digit_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Job a q base c k b xs ys) (args : ScanArgs q base c k b xs ys r)
    (buf : Buffer q m (prior b ys q.s))
    (hi : i < k) (hc : Child q m base c i (bucket xs b i))
    (acc : m 6 0=(prior b xs i).length) (ha : m 1 0+between b xs ys i ≤ a.N*a.N) :
    ∃ v, Run a.w a.s digitCode (put r 32 i) m v (expense q.B b ys i) ∧
      Progress q m v base c k b i xs ys := by
  let l := (bucket ys b i).length
  let off := (prior b ys i).length
  let old := (bucket xs b i).length
  let dst := loc base c i
  let r0 := put r 32 i
  let r1 := put r0 33 off
  let r2 := put r1 34 l
  let r3 := put r2 35 old
  let r4 := put r3 36 dst
  have f0 := f.extend 32 i (by decide)
  have f1 := f0.extend 33 off (by decide)
  have f3 := (f1.extend 34 l (by decide)).extend 35 old (by decide)
  have f4 := f3.extend 36 dst (by decide)
  have is := hi.trans_le g.small
  have iu := is.trans q.s_lt
  have im := iu.le.trans h.up
  have et : Eval a.w a.s r0 m (.reg 41) (enc q.h (classify b ys)) :=
    .regEq (by simp +decide [r0,args.tags]) (h.small g.tag.le)
  have ei : Eval a.w a.s r0 m (.reg 32) i := .regEq put_eq (a.small im)
  have eo : Eval a.w a.s r0 m (lookup2 20 (.reg 41) (.reg 32)) off := by
    apply Eval.change (Recipe.eval2 offset t.offset h f0.toFixed et ei g.tag iu trivial)
    change countLt q.h _ q.M i = _
    rw [← g.length]
    exact countLt_enc (g:= (· % b)) g.value _
  have et1 : Eval a.w a.s r1 m (.reg 41) (enc q.h (classify b ys)) :=
    .regEq (by simp +decide [r1,r0,args.tags]) (h.small g.tag.le)
  have ei1 : Eval a.w a.s r1 m (.reg 32) i := .regEq (by simp [r1,r0]) (a.small im)
  have el : Eval a.w a.s r1 m (lookup2 19 (.reg 41) (.reg 32)) l := by
    apply Eval.change (Recipe.eval2 freq t.freq h f1.toFixed et1 ei1 g.tag iu trivial)
    change countEq q.h _ q.M i = _
    rw [← g.length]
    exact countEq_enc (g:= (· % b)) g.value _
  have ep : Eval a.w a.s r2 m (.read 2 (.reg 32)) old :=
    .load (.regEq (by simp +decide [r2,r1,r0]) (a.small im)) (Fits.place im)
      hc.1 (a.small ((g.prev hi).trans g.zone.cn))
  have ed : Eval a.w a.s r3 m (E.reg 28+4*(E.reg 32*E.reg 31)) dst :=
    g.zone.eval hi (.regEq (by simp +decide [r3,r2,r1,r0,args.parent])
      (a.linear (by have := g.zone.endAt; omega)))
      (.regEq (by simp +decide [r3,r2,r1,r0,args.cap]) (a.small g.zone.cn))
      (.regEq (by simp +decide [r3,r2,r1,r0]) (a.small im))
  have args4 : MoveArgs dst (prior b ys i) (bucket xs b i) (bucket ys b i) r4 := by
    constructor <;> simp +decide [r4,r3,r2,r1,dst,l,off,old]
  obtain ⟨rest,ht⟩ : ∃ rest, prior b ys q.s = prior b ys i ++ bucket ys b i ++ rest :=
    pieces (· / b) (· % b) ys is
  have hv := g.validOut
  have hw := (prior_eq g.value).trans g.length
  rw [ht] at buf hv hw
  have hd : Digits q.R (bucket xs b i) :=
    fun _ e => (bucket_digits g.radix _ _ _ e).trans_le g.digit
  have room := g.zone.room hi
  have hl := g.fit i hi
  rw [bucket_append] at hl
  obtain ⟨u,hu,eu⟩ := move_run h f4 args4 buf hd hv hw
    (by unfold dst; omega) hc.2
  rw [← bucket_append] at eu
  have hp := post_run (m:=u) (r:=r4) (ys:=ys) (xs:=xs) (b:=b) im
    (by simp +decide [r4,r3,r2,r1,r0]) args4.len args4.old
    (by simp +decide [r4,r3,r2,r1,r0,args.size]) (by rw [eu.only 6 (by decide)]; exact acc)
    g.old ((g.fit i hi).trans g.zone.cn) (by rw [eu.only 1 (by decide)]; exact ha)
  refine ⟨_,(Run.bind eo (.bind el (.bind ep (.bind ed (hu.seq hp))))).more ?_,
    post_progress g.zone hi t eu (g.fit i hi)⟩
  change 14+(14+(2+(7+(((bucket ys b i).length/q.B+1)*210+40+1)+1)+1)+1)+1 ≤
    ((bucket ys b i).length/q.B+1)*300
  linarith [Nat.zero_le ((bucket ys b i).length/q.B)]

end Fast.Tab
