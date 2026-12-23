module

public import Convolution.Wide.Long

@[expose] public section
set_option autoImplicit false

/-!
A table can have long signed entries and short keys. This module charges
all of the bits of both the values and the intermediate sums.
-/

namespace MSSC.Wide

variable {A I : Type} [Model A] {n k d b t : I → Nat} {x : I → A} {v : I → Table}

abbrev Point {I : Type} (d : I → Nat) := AtList (fun i => cube (d i))

theorem full_loop (hp : ∀ i, 0 < k i) (w : Within n (fun i => 2^d i * k i^2) t) :
    Within n (fun i => 2^d i) t :=
  w.mono fun i => Nat.le_mul_of_pos_right _ (Nat.pow_pos (hp i))

theorem loop_linear (hp : ∀ i, 0 < k i) (w : Within n (fun i => 2^d i * k i) t) :
    Within n (fun i => 2^d i) t :=
  w.mono fun i => Nat.le_mul_of_pos_right _ (hp i)

theorem lower_bill (w : Within n (fun i => 2^d i * k i^2) t) :
    Within n (fun i => 2^d i * k i) t :=
  w.mono fun _ => Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem fill_bill (hd : Poly n d) (hp : ∀ i, 0 < k i)
    (hw : Within (fun z : Point d => n z.1)
      (fun z => bits (v z.1 z.2.val).natAbs) (fun z => k z.1)) :
    let l := fun i => (cube (d i)).map (fun a => (a,v i a))
    Within n (fun i => mass (l i) (fun p =>
      (Sized.size p.1 + (maxInput (l i) + bits (l i).length))))
      (fun i => 2^d i * k i) := by
  intro l
  have len (i) : (l i).length = 2^d i := by simp [l,length_cube]
  have mb : Within n (fun i => maxInput (l i)) k := by
    obtain ⟨a,h⟩ := hw
    refine ⟨a,fun i => maxInput_le ?_⟩
    intro p z
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp z
    exact h ⟨i,u,hu⟩
  have le : Poly n (fun i => bits (l i).length) := by
    simp only [len]
    exact (Small.pow2 hd).bits_nat
  have ha := (mb.add (le.within k)).reindex (@Sigma.fst I (fun i => {s // s ∈ cube (d i)}))
  have key : Poly (fun z : Point d => n z.1) (fun z => Sized.size z.2.val) := ShortRows.cube hd
  obtain ⟨a,h⟩ := ((key.within (fun z => k z.1)).add ha).scale_positive (fun z => hp z.1)
  refine ⟨a,fun i => ?_⟩
  dsimp only [l]
  rw [mass_map]
  apply Nat.le_trans (mass_bound (b := (n i+2)^a * k i) (fun s hs => h ⟨i,s,hs⟩))
  rw [length_cube,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

def scatter (hd : Poly n d) (hp : ∀ i, 0 < k i)
    (w : Within n (fun i => 2^d i * k i) t)
    (hw : Within (fun z : Point d => n z.1)
      (fun z => bits (v z.1 z.2.val).natAbs) (fun z => k z.1))
    (h : Work n x (fun i => (cube (d i)).map (fun a => (a,v i a))) t) :
    Work n x (fun i => support (cube (d i)) (v i)) t := by
  apply (h.thenDo ((Work.atom _ (.scatter Sized.law)).budget ((fill_bill hd hp hw).trans w))).change
  intro i; funext a
  exact tabulate (nodup_cube _) (v i) a

def Long.fill (hd : Param n x d) (hp : ∀ i, 0 < k i) (w : Within n (fun i => 2^d i * k i) t)
    (hv : Long (fun z : Point d => n z.1) (fun z => k z.1)
       (fun z => (x z.1,z.2.val)) (fun z => v z.1 z.2.val)) :
    Work n x (fun i => support (cube (d i)) (v i)) t := by
  apply scatter hd.poly hp w hv.size
  have h := loop_linear hp w
  apply ((hd.fast.cube hd.poly).code.budget h).collect (w := fun i _ => k i)
  · exact (((Fast.id _).snd.work _).both hv.code)
  · simp only [mass_const,length_cube,Nat.mul_add,Nat.mul_one]
    exact w.add h

def fill (hd : Param n x d) (hp : ∀ i, 0 < k i) (w : Within n (fun i => 2^d i * k i^2) t)
    (hv : Value (fun z : Point d => n z.1) (fun z => k z.1)
       (fun z => (x z.1,z.2.val)) (fun z => v z.1 z.2.val)) :
    Work n x (fun i => support (cube (d i)) (v i)) t :=
  Long.fill (k:=fun i => k i ^ 2) hd (fun _ => Nat.pow_pos (hp _)) w
    ⟨hv.code,hv.size.trans (.by_le fun _ => Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩

def read (hd : Param n x d) (hp : ∀ i, 0 < k i) (w : Within n (fun i => 2^d i * k i) t)
    (hb : Within n b k) (h : Fast n x (fun i => encode (d i) (v i)))
    (bound : ∀ i a, (v i a).natAbs ≤ 2^b i)
    (off : ∀ i a, a.length ≠ d i → v i a = 0) : Work n x v t := by
  have cw := loop_linear hp w
  let l i := cube (d i)
  let f i := encode (d i) (v i)
  have h₁ : Work n x (fun i => (l i).map (fun a => (a,v i a))) t := by
    have bill : Within n (fun i => (l i).length + 1) t := by
      simp only [l,length_cube]; exact cw.add ((Poly.const 1).within _)
    exact ((((hd.fast.cube hd.poly).code.budget cw).both
      (h.work _)).thenDo ((Work.zip l f).budget bill)).change fun _ => zip_entries _ _
  have sz : Within (fun z : Point d => n z.1)
      (fun z => bits (v z.1 z.2.val).natAbs) (fun z => k z.1) :=
    bit_cost (fun _ => bound ..) (hb.reindex Sigma.fst)
  apply (scatter hd.poly hp w sz h₁).change
  intro i; funext a
  simp only [support,mem_cube]
  split
  · rfl
  · exact (off _ _ ‹_›).symm

end MSSC.Wide
