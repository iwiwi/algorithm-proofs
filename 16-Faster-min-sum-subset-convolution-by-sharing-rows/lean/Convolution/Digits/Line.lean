module

public import Convolution.Digits.Path

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! An indexed array per level. Each key stores a singleton list, so
the group instruction can retain references to whole tables. -/

namespace MSSC.Heavy

abbrev Line (B : Type) := Nat → List B

def line {B : Type} (m : Nat) (f : Nat → B) : Line B :=
  group (Shifts.numbered m f)

abbrev Index {I : Type} (m : I → Nat) := AtList (fun i => List.range (m i))

variable {A B I : Type} [Model A] [Model B] {n m c b j : I → Nat} {x : I → A}
    {f : I → Nat → B} {d : I → B}

def indexCode (hm : Known n x m) :
    Known (fun p : Index m => n p.1) (fun p => (x p.1,p.2.val)) (fun p => p.2.val) :=
  (ShortRows.range hm.small).arg _

def readLine (h : Fast n x (fun i => line (m i) (f i))) (hd : Fast n x d)
    (hj : Known n x j) (hs : ∀ i, j i < m i) :
    Fast n x (fun i => f i (j i)) :=
  ((h.get hj).head hd).change fun i => Shifts.numbered_read _ _ (hs i)

def storeLine (hm : Known n x m) (hw : Within n m b)
    (g : Work n x (fun i => (List.range (m i)).map (f i)) b) :
    Work n x (fun i => line (m i) (f i)) b :=
  g.save ((Shifts.group_rows (hm.attach _) (Fast.id _).snd).budget hw)

def buildLine (hm : Known n x m) (hp : ∀ i, 0 < c i)
    (hw : Within n (fun i => m i*c i) b)
    (g : Work (fun p : Index m => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => c p.1)) :
    Work n x (fun i => line (m i) (f i)) b := by
  have hv : Within n m b := hw.mono fun i => Nat.le_mul_of_pos_right _ (hp i)
  apply storeLine hm hv
  apply (hm.range.budget hv).collect (w:=fun i _ => c i) g
  simp only [mass_const,List.length_range,Nat.mul_add,Nat.mul_one]
  exact hw.add hv

abbrev Data := Nat × Nat × Table × Table

def defaultNode (x : I → A) : Fast n x (fun _ => ((0,0,(fun _ => 0),(fun _ => 0)) : Data)) :=
  (Known.nat _ 0).fast.pair ((Known.nat _ 0).fast.pair ((Fast.zeroTable _).pair (Fast.zeroTable _)))

def Digit.nodes (q : Digit) (j : Nat) := line (2^j) (fun i => (q.node j i).data)
def Digit.values (q : Digit) (r : Rows) (j : Nat) := line (2^j) (q.answer r j)

end MSSC.Heavy
