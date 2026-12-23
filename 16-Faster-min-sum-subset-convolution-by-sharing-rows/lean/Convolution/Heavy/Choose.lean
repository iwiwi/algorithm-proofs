module

public import Convolution.Heavy.Screen

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Selecting the center takes a logarithmic number of doublings. -/

namespace MSSC.Heavy

variable {A B I : Type} [Model A] [Model B] [Sized B]
    {n v s w : I → Nat} {x : I → A} {l : I → List B} {u : I → B → Int} {d : I → B}

def choose (h : Screen n v s x l (fun i => pass (w i) (l i) (u i)))
    (length : Known n x (fun i => (l i).length)) (hd : Fast n x d) (m : I → Int) :
    Act n v x (fun i => winner (l i) (pass (w i) (l i) (u i)) (d i))
      (fun i => s i*s i + losses (l i) (u i) (m i) * s i) := by
  let f i := pass (w i) (l i) (u i)
  let b i := s i*s i + losses (l i) (u i) (m i)*s i
  let r i := bits (l i).length + 1
  let a i j := tried (l i) (f i) (reach j)
  have hr : Param n x r := length.bitSize.add (.const _ 1)
  have g : Act n v x (fun i => a i (r i)) b := by
    refine Act.iterate a hr.fast hr.poly ?_ ?_
    · exact ((Fast.nil _ B).act _ _).change fun _ => rfl
    · let X (p : Tick r) := (x p.1,p.2.val,a p.1 p.2.val)
      have z := Fast.id (n:=fun p : Tick r => n p.1) X
      have he := (h.pull (fun p : Tick r => p.1)).attach
        (fun p => (p.2.val,a p.1 p.2.val))
      refine he.progress (length.tick r a) ⟨z.snd.fst,hr.poly.tick⟩
        (fun _ => Nat.add_pos_left (Nat.mul_pos (h.pos _) (h.pos _)) _)
        (.by_le fun _ => Nat.le_add_right ..) z.snd.snd ?_
      intro p hp
      apply Nat.le_trans (Nat.mul_le_mul_right _ (prefix_cost hp (m p.1)))
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hs := Nat.le_mul_of_pos_right (s p.1) (h.pos p.1)
      unfold b
      omega
  apply g.keep.finish
  have q := Fast.id (n:=n) (fun i => (x i,a i (r i)))
  apply (q.snd.head ((h.get.attach _).head (hd.attach _))).change
  intro i
  simp [a,r,winner,tried,f,List.take_of_length_le (reach_all _)]

end MSSC.Heavy
