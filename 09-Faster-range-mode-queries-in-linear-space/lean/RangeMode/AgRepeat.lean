module

public import RangeMode.AgScore

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

/-- A counting loop with an arbitrary semantic invariant. The two extra
fetches per iteration are the guard and the return branch. -/
theorem Goes.times {a : Arena} {b : Block} {p q n : Nat}
    {Inv : Nat → Tape → Tape → Prop} {t : Nat → Nat} {r m : Tape}
    (init : Inv 0 r m) (done : ∀ u v, Inv n u v → u q ≤ u p)
    (step : ∀ i<n, ∀ u v, Inv i u v → u p<u q ∧
      ∃ x y, Goes a b u v x y (t i) ∧ Inv (i+1) x y) :
    ∃ x y, Goes a (Block.loop p q b) r m x y
      (1+total n (fun i => t i+2)) ∧ Inv n x y := by
  let s := fun j => total j (fun i => t i+2)
  have aux (d j : Nat) (h : j+d=n) (u v : Tape) (hi : Inv j u v) :
      ∃ x y, Goes a (Block.loop p q b) u v x y (1+s n-s j) ∧ Inv n x y := by
    induction d generalizing j u v with
    | zero =>
      have hj : j=n := h
      subst j
      exact ⟨u,v,(Goes.done (done _ _ hi)).le (by omega),hi⟩
    | succ d ih =>
      obtain ⟨hp,x,y,hg,hj⟩ := step j (by omega) _ _ hi
      obtain ⟨z,w,go,hz⟩ := ih (j+1) (by omega) _ _ hj
      have ht : s (j+1) ≤ s n := Fine.small_offset (by omega)
      have eq : s (j+1)=s j+(t j+2) := rfl
      exact ⟨z,w,(Goes.more hp hg go).le (by omega),hz⟩
  exact aux n 0 (Nat.zero_add _) r m init

def Block.moves (dst src : Nat) : Nat → Block
  | 0 => Block.skip
  | j+1 => (moves dst src j).seq (Block.mov (dst+j) (src+j))

def Segment (r : Tape) (pos n : Nat) (v : Tape) := ∀ j<n, r (pos+j)=v j

theorem Segment.keep {r r' v : Tape} {p n k : Nat} (h : Segment r p n v)
    (hr : EqTo k r' r) (hp : p+n≤k) : Segment r' p n v := by
  intro j hj
  rw [hr _ (by omega),h j hj]

theorem Goes.moveAll {a : Arena} {r m : Tape} {d s n : Nat} (h : d+n ≤ s) :
    ∃ v, Goes a (Block.moves d s n) r m v m n ∧ EqTo d v r ∧
      Segment v d n (fun j => r (s+j)) ∧ ∀ j, s≤j → v j = r j := by
  induction n with
  | zero => exact ⟨r,.skip,EqTo.refl _ _,fun _ hj => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,go,eq,hv,hs⟩ := ih (by omega)
    rw [Block.moves]
    refine ⟨_,go.seq (Goes.mov (d+n) (s+n)),eq.put (by omega) _,?_,?_⟩
    · intro j hj
      rw [put]
      split
      · rename_i he
        rw [show j=n by omega,hs _ (by omega)]
      exact hv _ (by omega)
    intro j hj
    rw [put,ite_eq_right (by omega),hs _ hj]

theorem Segment.trans {r s u : Tape} {p q n : Nat} (h : Segment r p n (fun j => s (q+j)))
    (hs : Segment s q n u) : Segment r p n u :=
  fun i hi => (h i hi).trans (hs i hi)

end RangeMode.AG
