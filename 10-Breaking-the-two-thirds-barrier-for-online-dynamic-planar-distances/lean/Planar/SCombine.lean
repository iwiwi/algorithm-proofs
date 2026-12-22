module
public import Planar.SAtlas

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell Credit
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
  {v t s w : I → Nat} {A B : I → Type} {X : I → Cell}
  {L : ∀ i, List (A i)} {code : ∀ i, A i → Cell}
  {x y : ∀ i, A i → Nat}

theorem Bound.pull (u : G.Bound s t) (z : Access G H r) :
    H.Bound (fun j => s (r j)) (fun j => t (r j)) := by
  obtain ⟨e,h⟩ := u
  exact ⟨e,fun j => by simpa only [scale,log,z.size] using h (r j)⟩

theorem Bound.add (u : G.Bound s t) (p : G.Bound w t) :
    G.Bound (fun i => s i+w i) t := by
  obtain ⟨a,h⟩ := u;obtain ⟨b,k⟩ := p
  refine ⟨a+b+1,fun i => Nat.le_trans (Nat.add_le_add (h i) (k i)) ?_⟩
  rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (G.join a b i)

theorem Bound.shrink (u : G.Bound s t) (p : ∀ i, w i ≤ s i) :
    G.Bound w t := (Bound.le G p).trans u

theorem Bound.more (u : G.Bound s t) (p : ∀ i, t i ≤ w i) :
    G.Bound s w := u.trans (Bound.le G p)

theorem Bound.self (G : Ctx I) (s : I → Nat) : G.Bound s s := Bound.le G (fun _ => Nat.le_refl _)

theorem Bound.constant (u : G.Small s) : G.Bound s t :=
  Bound.product u (by intro i;rw [Nat.mul_add,Nat.mul_one];omega)

theorem Bound.count (u : G.Bound s t) (p : G.Count t) : G.Count s := by
  obtain ⟨e,h⟩ := u
  have l : G.Small (G.scale e) := ⟨_,fun i => Nat.le_refl _⟩
  exact (l.count.mul (p.add (Count.const _ 1))).mono h

theorem Bound.sum (u : (G.atItem L code).Bound (fun j => x j.i j.x) (fun j => y j.i j.x)) :
    G.Bound (fun i => total (x i) (L i))
      (fun i => (L i).length + total (y i) (L i)) := by
  obtain ⟨e,h⟩ := u
  refine ⟨e,fun i => ?_⟩
  have z := total_le (L i) (x i) (fun a => G.scale e i*(y i a+1)) (by
    intro a u
    obtain ⟨b,c,z⟩ := List.append_of_mem u
    exact h ⟨i,a,c,⟨b,z.symm⟩⟩)
  rw [total_scale,total_add,total_const,Nat.one_mul] at z
  exact Nat.le_trans z (Nat.mul_le_mul_left _ (by dsimp only;omega))

theorem Bound.repeated (p : G.Small (fun i => (L i).length)) (t : I → Nat) :
    G.Bound (fun i => (L i).length + total (fun _ => t i) (L i)) t := by
  apply Bound.product p
  intro i;rw [total_const,Nat.mul_add,Nat.mul_one,Nat.mul_comm];omega

theorem flattenPaid (xs : G.Fast (fun i => seq (code i) (L i)))
    (z : ∀ i, B i → Cell) (p : ∀ i, A i → List (B i)) (w : ∀ i, A i → Nat)
    (h : (G.atItem L code).Paid (fun j => seq (z j.i) (p j.i j.x)) (fun j => w j.i j.x))
    (q : (G.atItem L code).Bound (fun j => (p j.i j.x).length) (fun j => w j.i j.x)) :
    G.Paid (fun i => seq (z i) ((L i).flatMap (p i)))
       (fun i => (L i).length + total (w i) (L i)) := by
  let v := fun i (l : List (A i)) => seq (z i) (l.flatMap (p i))
  apply foldSum xs v G.null w
  apply (h.pull (tail_access G L code v)).bind
  have a := (tail_code G L code v).ext (fun j => seq (z j.i) (p j.i j.x))
  refine Paid.same ((append (A:=fun j : Item L => B j.i)
    (code:=fun j => z j.i) (L:=fun j => p j.i j.x) (R:=fun j => j.xs.flatMap (p j.i))
    (localVal ..) a).weaken q) ?_
  intro i;simp only [v,List.flatMap_cons]


variable {T V : I → Type} {g : ∀ i, T i → Nat} {e : ∀ i, V i → Nat}
    {R S : ∀ i, List (Rect (T i) (V i))}

structure Plot (G : Ctx I) {T V : I → Type} (g : ∀ i, T i → Nat) (e : ∀ i, V i → Nat)
    (R : ∀ i, List (Rect (T i) (V i))) (t : I → Nat) : Prop where
  write : G.Paid (fun i => seq (Rect.raw (g i) (e i)) (R i)) t
  cards : G.Bound (fun i => (R i).length) t
  dim : G.Bound (fun i => Rect.volume (R i)) t

theorem Plot.ofCover (p : G.Paid (fun i => seq (Rect.raw (g i) (e i)) (R i)) t)
    {d : ∀ i, T i → V i → V i → Nat} {m : ∀ i, T i → V i → V i → Prop}
    (h : ∀ i, Rect.Tiling (d i) (R i) (m i))
    (a : G.Bound (fun i => Rect.volume (R i)) t) :
    G.Plot g e R t := ⟨p,a.shrink (fun i => (h i).cover.count),a⟩

theorem Plot.weaken (p : G.Plot g e R s) (a : G.Bound s t) :
    G.Plot g e R t := ⟨p.write.weaken a,p.cards.trans a,p.dim.trans a⟩

theorem Plot.pull (p : G.Plot g e R t) (a : Access G H r) :
    H.Plot (T:=fun j => T (r j)) (V:=fun j => V (r j)) (fun j => g (r j)) (fun j => e (r j))
      (fun j => R (r j)) (fun j => t (r j)) :=
  ⟨p.write.pull a,p.cards.pull a,p.dim.pull a⟩

theorem Plot.merge (p : G.Plot g e R t) (a : G.Plot g e S t) :
    G.Plot g e (fun i => R i ++ S i) t := by
  constructor
  · apply (p.write.pair a.write).bind
    exact (append (A:=fun i => Rect (T i) (V i)) (code:=fun i => Rect.raw (g i) (e i))
      (L:=R) (R:=S) (Fast.left (localVal ..)) (Fast.right (localVal ..))).weaken p.cards
  · exact (p.cards.add a.cards).shrink (by simp)
  · exact (p.dim.add a.dim).shrink (by simp [Rect.add_volume])

theorem Plot.join (xs : G.Fast (fun i => seq (code i) (L i)))
    (g : ∀ i, T i → Nat) (e : ∀ i, V i → Nat)
    (z : ∀ i, A i → List (Rect (T i) (V i))) (w : ∀ i, A i → Nat)
    (a : (G.atItem L code).Plot (T:=fun j => T j.i) (V:=fun j => V j.i) (fun j => g j.i)
      (fun j => e j.i) (fun j => z j.i j.x) (fun j => w j.i j.x)) :
    G.Plot g e (fun i => (L i).flatMap (z i)) (fun i => (L i).length + total (w i) (L i)) := by
  refine ⟨flattenPaid (B:=fun i => Rect (T i) (V i)) xs (fun i => Rect.raw (g i) (e i))
    z w a.write a.cards,?_,?_⟩
  · apply (Bound.sum (x:=fun i x => (z i x).length) (y:=w) a.cards).shrink
    intro i
    generalize L i = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih => rw [List.flatMap_cons,List.length_append,total];exact Nat.add_le_add_left ih _
  · apply (Bound.sum (x:=fun i x => Rect.volume (z i x)) (y:=w) a.dim).shrink
    intro i;rw [Rect.flat_volume];exact Nat.le_refl _

theorem Plot.repeatSmall (xs : G.Fast (fun i => seq (code i) (L i)))
    (k : G.Small (fun i => (L i).length))
    (g : ∀ i, T i → Nat) (e : ∀ i, V i → Nat)
    (z : ∀ i, A i → List (Rect (T i) (V i))) (w : I → Nat)
    (a : (G.atItem L code).Plot (T:=fun j => T j.i) (V:=fun j => V j.i) (fun j => g j.i)
      (fun j => e j.i) (fun j => z j.i j.x) (fun j => w j.i)) :
    G.Plot g e (fun i => (L i).flatMap (z i)) w :=
  (Plot.join xs g e z (fun i _ => w i) a).weaken (Bound.repeated k w)

end Planar.SCPU.Ctx
