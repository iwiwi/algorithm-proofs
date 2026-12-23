module

public import Convolution.Heavy.Checks

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The prefix budget uses the losses only in the proof. No loss
count, minimum or stopping position is an input to the program. -/

namespace MSSC.Heavy

open Wide

structure Screen {I A B : Type} [Model A] [Model B] [Sized B]
    (n v s : I → Nat) (x : I → A) (l : I → List B) (f : I → B → Bool) where
  pos : ∀ i, 0 < s i
  pace : ∀ i, s i ≤ v i + 1
  get : Fast n x l
  small : ShortRows n l
  check : Work (fun i : AtList l => n i.1) (fun i => (x i.1,i.2.val))
    (fun i => f i.1 i.2.val) (fun i => s i.1*s i.1)

namespace Screen

variable {A B C I J : Type} [Model A] [Model B] [Sized B] [Model C]
    {n v s j b : I → Nat} {x : I → A} {l : I → List B} {f : I → B → Bool}

def pull (h : Screen n v s x l f) (p : J → I) :
    Screen (fun z => n (p z)) (fun z => v (p z)) (fun z => s (p z))
      (fun z => x (p z)) (fun z => l (p z)) (fun z => f (p z)) :=
  ⟨fun _ => h.pos _,fun _ => h.pace _,h.get.pull p,h.small.pull p,
    h.check.pull (fun z : AtList (fun j => l (p j)) => ⟨p z.1,z.2⟩)⟩

def attach (h : Screen n v s x l f) (y : I → C) :
    Screen n v s (fun i => (x i,y i)) l f := by
  have a := Fast.id (n:=fun z : AtList l => n z.1) (fun z => ((x z.1,y z.1),z.2.val))
  exact ⟨h.pos,h.pace,h.get.attach _,h.small,(a.fst.fst.pair a.snd).before h.check⟩

def scan (h : Screen n v s x l f) (ht : Known n x j) (hz : ∀ i, 0 < b i)
    (hc : Within n (fun i => s i*s i) b)
    (cost : Within n (fun i => j i * s i) b) :
    Act n v x (fun i => tried (l i) (f i) (j i)) b := by
  let r i := (l i).take (j i)
  have g := (take h.get ht (cost.mono (fun i => Nat.le_mul_of_pos_right _ (h.pos i)))).code
  let p (z : AtList r) : AtList l := ⟨z.1,z.2.val,List.mem_of_mem_take z.2.property⟩
  have a : Act n v (fun i => (x i,r i)) (fun i => (r i).filter (f i)) b :=
    checks (h.check.pull p) h.pos h.pace hz hc (cost.mono fun _ =>
        Nat.mul_le_mul_right _ (List.length_take_le ..))
      (Small.reindex h.small p)
  exact ((g.act v).save a).finish (first (Fast.id _))

def progress (h : Screen n v s x l f) (length : Known n x (fun i => (l i).length))
    (hj : Param n x j) (hz : ∀ i, 0 < b i)
    (hc : Within n (fun i => s i*s i) b)
    (hs : Fast n x (fun i => tried (l i) (f i) (reach (j i))))
    (cost : ∀ i, tried (l i) (f i) (reach (j i)) = [] →
      ((l i).take (reach (j i+1))).length * s i ≤ 5*b i) :
    Act n v x (fun i => tried (l i) (f i) (reach (j i+1))) b := by
  let len i := (l i).length
  let t i := min (reach (j i+1)) (len i)
  have h' : Known n x (fun i => reach (j i+1)) :=
    (hj.add (.const _ 1)).pow2.sub (.nat _ 1)
  have aux (hl : Known n x len) : Known n x t := h'.min hl
  apply hs.empty.branchAct
  · let Z := {i // (tried (l i) (f i) (reach (j i))).isEmpty = true}
    have a : Within (fun z : Z => n z.val) (fun z => t z.val*s z.val)
        (fun z => b z.val) := by
      apply ((Within.refl _ _).factor (.const 5)).mono
      intro z
      have he := cost z.val (List.isEmpty_iff.mp z.property)
      rw [List.length_take] at he
      exact Nat.le_trans he (Nat.le_of_eq (Nat.mul_comm ..))
    apply ((h.pull Subtype.val).scan ((aux length).pull Subtype.val)
      (fun _ => hz _) (hc.reindex Subtype.val) a).change
    · intro z
      unfold tried t len
      rw [← List.take_take,List.take_length]
  · apply ((hs.pull Subtype.val).act _ _).change
    exact fun z => (freeze (by intro e; have := z.property; simp [e] at this)).symm

end Screen
end MSSC.Heavy
