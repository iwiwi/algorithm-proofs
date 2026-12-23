module

public import Convolution.Wide.Minimum

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC.Wide

def costs (p : Input) (s : Mask) := (splits s).map (fun u => p.f u.1 + p.g u.2)

theorem costs_pos (p : Input) (s : Mask) : 0 < (costs p s).length := by
  rw [costs,List.length_map]
  exact splits_pos _

theorem costs_bound (p : Input) (s : Mask) (u : Int) (h : u ∈ costs p s) :
    u.natAbs ≤ 2^(p.b+1) := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  rw [Nat.pow_succ]
  apply Nat.le_trans (Int.natAbs_add_le ..)
  have := p.smallF z.1
  have := p.smallG z.2
  omega

theorem least_eq (p : Input) (s : Mask) (h : s.length = p.n) : least (costs p s) = p.solve s := by
  obtain ⟨hu,hv⟩ := least_spec (costs_pos p s)
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hu
  obtain ⟨⟨a,b,hc,e⟩,hm⟩ := p.correct.2 s h
  apply Int.le_antisymm
  · exact hv _ (List.mem_map.mpr ⟨(a,b),hc.mem,e.symm⟩)
  · rw [← he]
    exact hm _ _ (cut_of_mem hz)

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Input}
    {s : I → Mask}

def one (h : Fast n x (fun i => (p i).data)) (hs : Known n x s) :
    Work n x (fun i => least (costs (p i) (s i))) (fun i => ((p i).b+1)*2^pop (s i)) := by
  let l i := splits (s i)
  let t i := ((p i).b+1)*2^pop (s i)
  have hz := (ShortRows.splits hs.small).arg x
  have f := ((h.snd.snd.fst).member l).get hz.fst
  have g := ((h.snd.snd.snd).member l).get hz.snd
  have hw : Within (fun z : AtList l => n z.1) (fun z => (p z.1).b) (fun z => (p z.1).b+1) :=
    .by_le fun _ => Nat.le_succ _
  have a := linear .add (fun _ _ => rfl) f g
    (bit_cost (fun z => Nat.le_of_lt ((p z.1).smallF _)) hw)
    (bit_cost (fun z => Nat.le_of_lt ((p z.1).smallG _)) hw)
  have h₁ : Within n (fun i => 2^pop (s i)) t :=
    .by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₂ : Within n (fun i => 2^pop (s i)*((p i).b+1)) t :=
    .by_le fun _ => Nat.le_of_eq (Nat.mul_comm ..)
  have e : Work n x (fun i => costs (p i) (s i)) t := by
    apply (hs.splits.code.budget h₁).collect (w := fun i _ => (p i).b+1) a
    simp only [mass_const,length_splits,Nat.mul_add,Nat.mul_one]
    exact h₂.add h₁
  apply scan e _ (fun _ => costs_pos ..) (fun i => costs_bound (p i) (s i))
    (Within.refl _ _) _ _
  · simp only [costs,List.length_map,length_splits]
    exact Small.pow2 (hs.small.length.mono fun _ => pop_le _)
  · simpa only [costs,List.length_map,length_splits] using h₁
  · simpa only [costs,List.length_map,length_splits] using h₂

def slice {e : I → Nat} (h : Fast n x (fun i => (p i).data)) (he : Param n x e)
    (hu : Known n x s) (len : ∀ i, (s i).length+e i = (p i).n) :
    Work n x (fun i => (cube (e i)).map (fun v => (p i).solve (s i++v)))
      (fun i => ((p i).b+1)*2^pop (s i)*3^e i) := by
  let l i := cube (e i)
  let t i := ((p i).b+1)*2^pop (s i)*3^e i
  have hs := (hu.member l).append ((ShortRows.cube he.poly).arg x)
  have hv := (one (p := fun z : AtList l => p z.1) (h.member l) hs).change
    (y' := fun z => (p z.1).solve (s z.1++z.2.val)) fun z => least_eq _ _
      (by rw [List.length_append,mem_cube.mp z.2.property,len])
  have h₁ : Within n (fun i => 2^e i) t :=
    .by_le fun _ => Nat.le_trans (Nat.pow_le_pow_left (by decide) _)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))))
  have hc := (he.fast.cube he.poly).code.budget h₁
  apply hc.collect (f := fun i v => (p i).solve (s i++v))
    (w := fun i v => ((p i).b+1)*2^pop (s i++v)) hv
  simp only [mass_add,mass_const,length_cube,Nat.mul_one,pop_append,Nat.pow_add,
    mass_mul_left,cube_power,← Nat.mul_assoc]
  exact (Within.refl n t).add h₁

end MSSC.Wide
