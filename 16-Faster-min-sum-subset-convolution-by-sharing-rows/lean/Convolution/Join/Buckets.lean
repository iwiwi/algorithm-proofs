module

public import Convolution.Join.Build

@[expose] public section
set_option autoImplicit false

/-! Equality join by grouping one side, with explicit work for all returned pairs. -/

namespace MSSC

abbrev Request := Pair × Pair
abbrev Offer := Pair × Mask
abbrev Ticket := Pair × Mask × Bool × Nat
abbrev Sides := List Request × List Offer
abbrev Link := Request × Offer

def size (r : Sides) := r.1.length + r.2.length
def pairs (r : Sides) := cross r.1 r.2

def bins (r : List Offer) (b : Offer → Ticket) :=
  group (r.map fun y => (b y,y))

def joined (r : Sides) (a : Request → Ticket) (b : Offer → Ticket) : List Link :=
  r.1.flatMap fun x => (bins r.2 b (a x)).map fun y => (x,y)

theorem bins_eq (l : List Offer) (b : Offer → Ticket) (z : Ticket) :
    bins l b z = l.filter fun y => decide (b y = z) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold bins group at ih ⊢
    by_cases h : b x = z <;> simp [h,ih] at *

theorem joined_eq (r : Sides) (a : Request → Ticket) (b : Offer → Ticket) :
    joined r a b = (pairs r).filter (fun p => decide (b p.2 = a p.1)) := by
  unfold joined pairs cross
  simp [bins_eq,List.filter_flatMap,List.filter_map,Function.comp_def]

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {r : I → Sides}
    {a : I → Request → Ticket} {b : I → Offer → Ticket}

def join_work (hr : Fast n x r)
    (ha : Known (fun p : AtList (fun i => (r i).1) => n p.1)
      (fun p => (x p.1,p.2.val)) (fun p => a p.1 p.2.val))
    (hb : Known (fun p : AtList (fun i => (r i).2) => n p.1)
      (fun p => (x p.1,p.2.val)) (fun p => b p.1 p.2.val)) :
    Batch n x (fun i => joined (r i) (a i) (b i))
      (fun i => size (r i) + (joined (r i) (a i) (b i)).length) := by
  let out i := joined (r i) (a i) (b i)
  let budget i := size (r i) + (out i).length
  let l i := (r i).1
  let g i := bins (r i).2 (b i)
  have hg : Work n x g budget := by
    have h := (Batch.fast hr.snd).map (f := fun i y => (b i y,y))
      (hb.fast.pair (Fast.id _).snd)
    apply Work.weaken (a := fun i => (r i).2.length)
    · apply h.group
      obtain ⟨e,he⟩ := hb.small
      refine ⟨e,fun ⟨i,z,hz⟩ => ?_⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact he ⟨i,v,hv⟩
    · intro i; unfold budget size; omega
  apply Batch.bind hg.keep
  have hl := (Batch.fast (hr.fst.attach g)).grow (b := budget)
    (Within.by_le fun i => by unfold budget size; omega)
  let X i := (x i,g i)
  have hv : Fast n X g := (Fast.id _).snd
  have hx : Fast (fun p : AtList l => n p.1) (fun p => (X p.1,p.2.val))
      (fun p => (x p.1,p.2.val)) :=
    (Fast.id _).fst.fst.pair (Fast.id _).snd
  have hu := (hv.member l).get ((hx.feed ha.fast).see ha.small)
  apply hl.flat (f := fun i u => (g i (a i u)).map fun v => (u,v))
    (w := fun i u => (g i (a i u)).length)
  · apply (Batch.fast hu).map
    exact (Fast.id _).fst.snd.pair (Fast.id _).snd
  · apply Within.by_le
    intro i; simp only [budget,out,joined,length_bind,List.length_map]
    exact Nat.le_add_left _ _

end MSSC
