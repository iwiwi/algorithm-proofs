module

public import Convolution.Chunks.Copies

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Construction of the adaptive prefix list, execution with serial
reuse, and ordered concatenation of the output. -/

namespace MSSC.Chunks

variable {I A : Type} [Model A] {n d i : I → Nat} {x : I → A} {s : I → Mask}

def quota_code (h : Param n x d) : Known n x (fun z => quota (d z)) :=
  (h.div 10).pow2.mul (((Known.nat _ 257998897).pow h.fast h.poly).div
    ((Known.nat _ 100000000).pow h.fast h.poly))

def branch_code (h : Param n x d) (v : Known n x s) :
    Fast n x (fun z => branch (d z) (s z)) := by
  have len : Param n x (fun z => (s z).length) := ⟨v.length.fast,v.small.length⟩
  have g := h.sub len
  have p : Param n x (fun z => pop (s z)) :=
    ⟨v.pop.fast,len.poly.mono fun _ => pop_le _⟩
  have t := (p.pow2.mul ((Known.nat _ 3).pow g.fast g.poly)).le (quota_code h)
  have f := v.append ((Known.bit _ false).cons (.nil _))
  have u := v.append ((Known.bit _ true).cons (.nil _))
  have a := v.fast.cons (.nil _ _)
  have b := f.fast.cons (u.fast.cons (.nil _ _))
  exact (t.cond a b).change fun z => by
    by_cases e : weight (d z) (s z) ≤ quota (d z)
    · simp [branch,e,show 2^pop (s z)*3^(d z-(s z).length) ≤ _ from e]
    · simp [branch,e,show ¬ 2^pop (s z)*3^(d z-(s z).length) ≤ _ from e]

theorem short (hd : Poly n d) (i : I → Nat) :
    ShortRows n (fun z => frontier (d z) (i z)) :=
  Small.bools ((hd.reindex Sigma.fst).mono fun z => (live z.2.property).1)

theorem count_peak (n d i : I → Nat) :
    Within n (fun z => (frontier (d z) (i z)).length) (fun z => peakRate (d z)) :=
  ((Within.refl _ _).factor (.const 12)).mono fun z =>
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (all_copies ..)

def list_code (h : Param n x d) :
    Work n x (fun z => frontier (d z) (d z)) (fun z => peakRate (d z)) := by
  let l z := frontier (d z)
  apply Work.iterate l h.fast h.poly
  · exact ((Fast.nil _ Bool).cons (.nil _ _)).work _
  · let X (z : Tick d) := (x z.1,z.2.val,l z.1 z.2.val)
    let N (z : Tick d) := n z.1
    let D (z : Tick d) := d z.1
    let u (z : Tick d) := l z.1 z.2.val
    have v := (Fast.id (n:=N) X).snd.snd
    have a : Param N X D := ⟨h.fast.tick d l,h.poly.reindex Sigma.fst⟩
    have b := (short a.poly (fun z => z.2.val)).arg X
    exact (v.work _).concatFast (f:=fun z => branch (D z))
      (count_peak N D (fun z => z.2.val)) (count_peak N D (fun z => z.2.val+1))
      (branch_code (a.member u) b)

def large : Act (fun x : High => x.val.n) (fun x => pace x.val.n) (fun x => x.val.data)
    (fun x => encode x.val.n x.val.solve) (fun x => charge x.val) := by
  let n (x : High) := x.val.n
  let t (x : High) := charge x.val
  let v (x : High) := pace x.val.n
  let X (x : High) := x.val.data
  let l (x : High) := frontier x.val.n x.val.n
  let y (x : High) := part x.val
  have h := Fast.id (n:=n) X
  have hn : Param n X n := ⟨h.fst,Poly.base _⟩
  have hu := (short hn.poly n).arg X
  have hd := hn.member l
  have he := hd.sub ⟨hu.length.fast,hu.small.length⟩
  have g : Work (fun z : AtList l => n z.1) (fun z => (X z.1,z.2.val))
      (fun z => y z.1 z.2.val) (fun z => t z.1) := by
    apply (Wide.slice (p:=fun z : AtList l => z.1.val) (h.member l) he hu
      (fun z => Nat.add_sub_of_le (live z.2.property).1)).budget
    exact ((Within.refl _ _).factor (.const 4)).mono fun z => child _ _ z.2.property
  have a : Act n v (fun x => (X x,l x)) (fun x => (l x).map (y x)) t := by
    apply Act.serial (f:=y) (u:=fun _ => 0) (g.act _)
    · exact ((Within.refl _ _).factor (.const (3^11*2))).mono fun _ => serial_bill _
    · exact ⟨fun x => span x.val,fun x => part_size x.val,
        ((Within.refl _ _).factor (.const 72)).mono fun _ => copies _⟩
  have hf : Work n (fun x => (l x).map (y x)) (fun x => encode x.val.n x.val.solve) t := by
    apply ((Work.flatten (n:=n) (fun x => (l x).map (y x))).budget ?_).change
      (fun _ => outputs ..)
    exact ((Within.refl _ _).factor (.const 72)).mono fun _ => walk _
  exact ((((list_code hn).weaken (fun _ => one _)).act v).save a).thenDo (hf.act _)

end MSSC.Chunks
