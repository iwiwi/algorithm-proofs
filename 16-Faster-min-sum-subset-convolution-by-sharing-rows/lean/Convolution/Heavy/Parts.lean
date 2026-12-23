module

public import Convolution.Heavy.Partition

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Sequential execution with workspace reuse. The final scan charges
the full bit widths of all partial minima. -/

namespace MSSC.Heavy

def piecePrice (q : Digit) (l : List Item) :=
  lanes q.n * q.w + l.length * lanes q.n

namespace Row
variable {A I : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item}

abbrev fan {I : Type} (q : I → Digit) := fun i => lanes (q i).n
abbrev blocks {I : Type} (q : I → Digit) (l : I → List Item) :=
  fun i => ids (fan q i) (l i)
abbrev bill {I : Type} (q : I → Digit) (l : I → List Item) := fun i => piecePrice (q i) (l i)

theorem range_cost (h : Row n x q s l) :
    Within n (fun i => (blocks q l i).length*(q i).w) (bill q l) := by
  apply Within.by_le
  intro i
  unfold blocks bill piecePrice fan
  rw [h.data.wide,stride,Nat.add_comm,← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (bounded_ids ..))
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (lanes_pos _))) _

def parts (h : Row n x q s l) (hi : Fast n x (blocks q l))
    (ht : Fast n x (fun i => pieces (fan q i) (l i))) :
    Act n (speed q) x (fun i => (blocks q l i).map (partialMin (q i) (fan q i) (l i))) (bill q l) := by
  let a := blocks q l
  have g := (h.member a).scanPiece (ht.member a) (h.data.lanesCode.member a)
    (fun _ => lanes_pos _) ((h.id_short (fan q)).arg x)
  have p (i) : 0 < piecePrice (q i) (l i) :=
    Nat.add_pos_left (Nat.mul_pos (lanes_pos _) (h.data.pos _)) _
  have hc := serial_price (v:=speed q) (s:=fan q) (m:=width q)
    (fun _ => lanes_pos _) h.data.pos (fun _ => Nat.le_trans (serial_le _) (Nat.le_succ _))
    p h.range_cost
  apply (hi.act _ _).save
  refine serial (c:=fun i => fan q i * (q i).w) g (.by_le fun _ => Nat.le_add_right ..) hc ?_
  refine ⟨fun i => (q i).w+2+2,fun i j _ => Wide.bit_bound (h.absPiece i _ j),?_⟩
  apply (h.range_cost.factor (.const 6)).mono
  intro i
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by dsimp only; have := h.data.pos i; omega)

def finish (h : Row n x q s l) (hi : Fast n x (blocks q l))
    (ht : Fast n x (fun i => pieces (fan q i) (l i))) :
    Act n (speed q) x (fun i => leastAt (q i) (l i)) (bill q l) := by
  let v i := (blocks q l i).map (partialMin (q i) (fan q i) (l i))
  have e : Within n (fun i => (v i).length * (q i).w) (bill q l) := by
    simp only [v,List.length_map]; exact h.range_cost
  have u : Work n v (fun i => Wide.least (v i)) (bill q l) := by
    refine Wide.scan (b:=fun i => (q i).w+2) (k:=width q) ((Fast.id v).work _) ?_ ?_ ?_
      ((Within.refl _ _).add ((Poly.const 2).within _))
      (e.mono fun _ => Nat.le_mul_of_pos_right _ (h.data.pos _)) e
    · simp only [v,List.length_map]; exact h.id_length (fan q)
    · intro i; simp [v,blocks,ids]
    · intro i a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact h.absPiece ..
  exact ((h.parts hi ht).thenDo (u.act _)).change fun _ => aggregate _ _ (h.pos _)

def grouped (h : Row n x q s l) :
    Act n (speed q) x (fun i => leastAt (q i) (l i)) (bill q l) := by
  let k i := (l i).length
  let z i := (ids (fan q i) (l i),pieces (fan q i) (l i))
  have hd : Within n k (bill q l) := .by_le fun _ =>
    Nat.le_trans (Nat.le_mul_of_pos_right _ (lanes_pos _)) (Nat.le_add_left ..)
  have g := h.attach k
  have len := (Fast.id (n:=n) (fun i => (x i,k i))).snd.see h.small
  have u := g.partition len g.data.lanesCode
  have f := (Fast.id (n:=n) (fun i => ((x i,k i),z i))).snd
  exact (h.length.budget hd).saveAct ((u.budget hd).saveAct
    ((g.attach z).finish f.fst f.snd))

end Row
end MSSC.Heavy
