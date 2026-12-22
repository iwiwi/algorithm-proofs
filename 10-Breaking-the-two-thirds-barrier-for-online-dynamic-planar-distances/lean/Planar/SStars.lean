module
public import Planar.SPanes

@[expose] public section

namespace Planar.SCPU.Rect
open Cell Credit QCircuit
variable {A B T V : Type} (x : V) (L X : List V)

def star : Rect Unit V := ⟨(),[x],L⟩
def stars := clean (X.map (fun v => star v L))

theorem star_tiles (d : V → V → Nat) :
    Tiling (fun _ => d) (stars L X) (fun _ x y => x ∈ X ∧ y ∈ L) := by
  apply cleaned
  · intro r u;obtain ⟨x,_,rfl⟩ := List.mem_map.mp u
    intro i j k l p v;change j < 1 at v;omega
  intro t x y
  simp [holds,star]
  constructor
  · rintro ⟨_,⟨z,h,rfl⟩,b,t⟩;simp only [List.mem_singleton] at b;exact ⟨b.symm ▸ h,t⟩
  · rintro ⟨m,u⟩;exact ⟨_,⟨x,m,rfl⟩,List.mem_singleton_self _,u⟩

theorem stars_size : volume (stars L X) ≤ (1+L.length)*X.length := by
  apply Nat.le_trans (clean_small _)
  rw [volume,total_map]
  exact Nat.le_of_eq (total_const X (1+L.length))

theorem move_raw (v : V → B) (u : T → A) (g : A → Nat) (e : B → Nat) (R : List (Rect T V)) :
    seq (raw g e) (R.map (push v u)) =
      seq (raw (fun t => g (u t)) (fun x => e (v x))) R := by
  induction R <;> simp_all [raw,push,seq_map]

end Planar.SCPU.Rect

namespace Planar.SCPU.Ctx
open Cell
variable {I : Type} {G : Ctx I} {T V A B : I → Type} {e : ∀ i, V i → Nat}
    {g : ∀ i, T i → Nat} {R : ∀ i, List (Rect (T i) (V i))} {s tag : I → Nat}
    {L X : ∀ i, List (V i)}

theorem Plot.flip (p : G.Plot g e R s) :
    G.Plot g e (fun i => (R i).map Rect.flip) s := by
  refine ⟨?_,p.cards.shrink (by simp),p.dim.shrink (by simp [Rect.flip_volume])⟩
  apply p.write.bind
  let H := G.extend (fun i => seq (Rect.raw (g i) (e i)) (R i))
  let code := fun i => Rect.raw (g i) (e i)
  have v := H.item_code (A:=fun i => Rect (T i) (V i)) R code
  apply Paid.same ((mapLinear (G:=H) (A:=fun i => Rect (T i) (V i)) (L:=R) (code:=code)
    H.here.right (fun i z => code i z.flip)
    (v.left.pair (v.right.right.pair v.right.left))).weaken p.cards)
  intro i;rw [seq_map]

theorem Plot.push (v : ∀ i, V i → B i) (u : ∀ i, T i → A i)
    (g : ∀ i, A i → Nat) (e : ∀ i, B i → Nat)
    (p : G.Plot (T:=T) (V:=V) (fun i t => g i (u i t)) (fun i x => e i (v i x)) R s) :
    G.Plot g e (fun i => (R i).map (Rect.push (v i) (u i))) s :=
  ⟨p.write.same (fun _ => (Rect.move_raw ..).symm),p.cards.shrink (by simp),
    p.dim.shrink (by simp [Rect.push_volume])⟩

theorem Plot.stars (v : G.Idx tag)
    (xs : G.Fast (fun i => seq (fun x => nat (e i x)) (X i)))
    (ys : G.Fast (fun i => seq (fun x => nat (e i x)) (L i)))
    (z : G.Small (fun i => (X i).length)) :
    G.Plot (T:=fun _ => Unit) (fun i _ => tag i) e
      (fun i => Rect.stars (L i) (X i)) (fun i => (L i).length) := by
  apply Plot.ofCover _ (fun i => Rect.star_tiles _ _ (fun _ _ => 0))
  · apply Bound.product z
    intro i
    rw [Nat.mul_comm,Nat.add_comm];exact Rect.stars_size ..
  let code := fun i x => nat (e i x)
  let out := fun i => Rect.raw (fun (_ : Unit) => tag i) (e i)
  let Z := fun i => (X i).map (fun x => Rect.star x (L i))
  have f := item_access G X code
  have m := mapLinear (A:=V) (L:=X) (code:=code) xs (fun i x => out i (Rect.star x (L i)))
    ((v.pull f).1.pair (((G.item_code X code).pair (G.atItem X code).null).pair (ys.pull f)))
  have p : G.Fast (fun i => seq (out i) (Z i)) :=
    (m.quick z).same (fun _ => (seq_map ..).symm)
  have y := raw_clean (T:=fun _ => Unit) (A:=V) (g:=fun i _ => tag i) (e:=e) (R:=Z) p
  exact (y.quick (z.le (by simp [Z]))).paid _

end Planar.SCPU.Ctx
