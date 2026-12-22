module

public import RangeMode.AgGainKeys

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits Tensor Bulk

def point (r s : Nat) (x : Int) : Matrix :=
  fun i j => if i=r ∧ j=s then x else 0

def weight (T : Tile) (u r s : Nat) := T.f u (point r s 1)

theorem split_pair {x b d : Nat} (hb : b<d) (a : Nat) :
    pair d a b=x ↔ a=x/d ∧ b=x%d := by
  constructor
  · rintro rfl
    rw [pair_fst hb,pair_snd hb]; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact Rule.pair_eta ..

theorem point_step {T : Tile} {u : Nat} (hu : u<T.M) (r s : Nat) (x : Int) :
    T.step u (point r s x)=point (r/T.R) (s/T.D) (x*weight T u (r%T.R) (s%T.D)) := by
  let z : Matrix := fun _ _ => 0
  have hz : T.f u z=0 := by
    have hh := (T.linear u hu).add 1 z z
    rw [show Mix 1 z z=z by funext i j; simp [Mix,z],Int.one_mul] at hh
    omega
  funext i j
  rw [Tile.step]
  conv => rhs; unfold point
  split
  · rename_i h
    rw [weight,←Int.add_zero (x*_),←hz,←(T.linear u hu).add]
    apply (T.linear u hu).ext
    intro a ha b hb
    simp only [window,point, Mix,z,split_pair ha,split_pair hb,h.left,h.right]
    simp
    split <;> simp
  rename_i h
  rw [←hz]
  apply (T.linear u hu).ext
  intro a ha b hb
  simp only [window,point,split_pair ha,split_pair hb,z]
  split <;> grind

def factorAt (T : Tile) (p r s : Nat) (j : Nat) :=
  weight T (p/T.M^j%T.M) (r/T.R^j%T.R) (s/T.D^j%T.D)

def coefficient (T : Tile) (p r s : Nat) : Nat → Int
  | 0 => 1
  | j+1 => coefficient T p r s j * factorAt T p r s j

theorem chain_point (T : Tile) (p r s j : Nat) :
    T.chain j p (point r s 1) =
      point (r/T.R^j) (s/T.D^j) (coefficient T p r s j) := by
  induction j with
  | zero => simp [coefficient,Tile.chain]
  | succ j ih =>
    rw [Tile.split_chain,ih,Tile.chain,Tile.chain,point_step (Nat.mod_lt _ T.hm),
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←Nat.pow_succ,←Nat.pow_succ,coefficient]
    rfl

def sliceAt (T : Tile) (X : Matrix) (r s j : Nat) : VectorI :=
  fun i => window X (T.R^j) (T.D^j) r s (i/T.D^j) (i%T.D^j)

def colWeights (T : Tile) (p j : Nat) : VectorI :=
  fun i => coefficient T p (i/T.D^j) (i%T.D^j) j

theorem unpack_step (T : Tile) {p j : Nat} (hp : p<T.M^j) (X : Matrix) (r s : Nat) :
    T.chain j p X r s =
      dot (T.R^j*T.D^j) (sliceAt T X r s j) (colWeights T p j) := by
  let g := T.grouped j
  have hl := (g.linear p hp).ext
  have h (v : VectorI) : g.E p v = g.f p (fun a b => v (pair (T.D^j) a b)) := rfl
  have he : g.E p (sliceAt T X r s j) = T.chain j p X r s := by
    rw [h,←T.chain_window j p r s X]
    apply hl
    intro a _ b hb
    simp only [sliceAt,pair_fst (show b<T.D^j from hb),pair_snd (show b<T.D^j from hb)]
  rw [←he,linear_dot (g.E_form p hp)]
  apply sumI_congr
  intro i hi
  have hD := Nat.pow_pos (n:=j) T.hd
  have hb : i/T.D^j<T.R^j := (Nat.div_lt_iff_lt_mul hD).mpr hi
  have hc := Nat.mod_lt i hD
  have hs : g.E p (spike i) = g.f p (point (i/T.D^j) (i%T.D^j) 1) := by
    rw [h]; apply hl
    intro a _ b hu
    simp only [spike,point,split_pair (show b<T.D^j from hu)]
  dsimp only
  rw [hs]
  have hu : g.f p (point (i/T.D^j) (i%T.D^j) 1) = colWeights T p j i := by
    change T.chain j p _ 0 0 = _
    rw [chain_point,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc]
    simp only [point,colWeights,and_self,↓reduceIte]
  rw [hu]

end RangeMode.AG
