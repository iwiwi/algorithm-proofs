module

public import Convolution.Wide.Returns

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC.Wide

def second : Act (fun x : High => x.val.n) (fun x => pace x.val.n) (fun x => x.val.data)
    (fun x => encode x.val.n x.val.solve) (fun x => allowance x.val) := by
  let n (x : High) := x.val.n
  let d (x : High) := batchBits x.val.n
  let e (x : High) := tailBits x.val.n
  let t (x : High) := allowance x.val
  let v (x : High) := pace x.val.n
  let X (x : High) := x.val.data
  let l (x : High) := cube (d x)
  let y (x : High) := block x.val
  have h := Fast.id (n := n) X
  have hn : Param n X n := ⟨h.fst,Poly.base _⟩
  have hd : Param n X d := hn.div 10
  have he : Param n X e := hn.sub hd
  have hu := (ShortRows.cube hd.poly).arg X
  have g : Work (fun p : AtList l => n p.1) (fun p => (X p.1,p.2.val))
      (fun p => y p.1 p.2.val) (fun p => t p.1) := by
    apply (slice (p := fun z : AtList l => z.1.val) (h.member l) (he.member l) hu
      (fun z => by rw [mem_cube.mp z.2.property]; exact parts _)).budget
    exact ((Within.refl _ _).factor (.const (3^30))).mono
      (fun z => child _ _ z.2.property)
  have a : Act n v (fun x => (X x,l x)) (fun x => (l x).map (y x)) t := by
    apply Act.serial (f := y) (u := fun _ => 0) (g.act _)
    · simp only [l,length_cube]
      exact ((Within.refl _ _).factor (.const 2)).mono fun _ => serial_bill _
    · refine ⟨fun x => span x.val,fun x => block_size x.val,?_⟩
      simp only [l,length_cube]
      exact ((Within.refl _ _).factor (.const 6)).mono fun _ => copies _
  have hc : Within n (fun x => 2^d x) t := by
    apply Within.by_le
    intro x
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 10))
    exact Nat.le_trans (cube_peak _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  have hf : Work n (fun x => (l x).map (y x)) (fun x => encode x.val.n x.val.solve) t := by
    apply ((Work.flatten (n:=n) (fun x => (l x).map (y x))).budget ?_).change (fun x => blocks x.val)
    exact ((Within.refl _ _).factor (.const 6)).mono fun _ => walk _
  exact ((((hd.fast.cube hd.poly).code.budget hc).act v).save a).thenDo (hf.act _)

/-- Flat-array schedule using short residue queries or grouped enumeration. -/
def program : Act Input.n (fun x => pace x.n) Input.raw
    (fun x => encode x.n x.solve) allowance :=
  ((tables.thenDo choose.keep).act _).thenDo (Act.test first.solve second)

end MSSC.Wide
