module
public import Planar.QBox

@[expose] public section

namespace Planar.QBox
open Planar.QCircuit Planar.QCircuit.Layout Planar.QOrder Planar.Credit
open scoped Classical

structure Bands (p : Plane) where
  w : Nat → Nat → Int
  top : Int

variable {p : Plane} (b : Bands p)

structure Data (X Y : List Nat) : Prop where
  row : ∀ i ∈ X, ∀ k ∈ Y, ∀ l ∈ Y, k < l → b.w i k = b.w i l ∨ b.w i k = b.w i l+2
  three : ∀ i ∈ X, ∀ k ∈ Y, b.w i k = b.top ∨ b.w i k = b.top-2 ∨ b.w i k = b.top-4
  safe : ∀ i ∈ X, ∀ j ∈ X, i < j → ∀ k ∈ Y, ∀ l ∈ Y, k < l →
    b.w i k = b.w j l → p i j k l

variable {X Y Z T : List Nat} {i j k l r : Nat}

def stable (Y : List Nat) (i : Nat) (c : Int) := ∀ k ∈ Y, b.w i k = c
def mixed (Y : List Nat) (i : Nat) := ∃ k ∈ Y, ∃ l ∈ Y, k < l ∧ b.w i k ≠ b.w i l

noncomputable def pass (X Y : List Nat) := part X (mixed b Y)

theorem pass_sub : pass b X Y ⊆ X := part_sub _

theorem stable_of (h : ¬mixed b Y i) (q : k ∈ Y) : stable b Y i (b.w i k) := by
  intro l t
  rcases Nat.lt_trichotomy k l with u|u|u
  · exact Classical.byContradiction fun e => h ⟨_,q,_,t,u,Ne.symm e⟩
  · rw [u]
  · exact Classical.byContradiction fun e => h ⟨_,t,_,q,u,e⟩

theorem Data.sub {b : Bands p} (a : Data b X Y) (u : Z ⊆ X) (v : T ⊆ Y) : Data b Z T :=
  ⟨fun _ h _ x _ y => a.row _ (u h) _ (v x) _ (v y),
    fun _ h _ x => a.three _ (u h) _ (v x),
    fun _ h _ g e _ x _ y => a.safe _ (u h) _ (u g) e _ (v x) _ (v y)⟩

theorem Data.disjoint {b : Bands p} (a : Data b X Y) (q : Block Y id (r+1)) (x : i ∈ X)
    (u : mixed b (left Y r) i) (v : mixed b (right Y r) i) : False := by
  obtain ⟨k,w,l,z,p',n⟩ := u
  obtain ⟨h,t,j,s,y,r⟩ := v
  have o := a.row i x _ (inside_left w) _ (inside_left z) p'
  have f := a.row i x _ (inside_right t) _ (inside_right s) y
  have g := a.row i x _ (inside_left z) _ (inside_right t) (start_end q z t)
  have d := a.row i x _ (inside_left w) _ (inside_right s) (start_end q w s)
  omega

theorem count_disjoint {N : Type} (L : List N) (P Q : N → Prop)
    (h : ∀ x ∈ L, P x → Q x → False) :
    (part L P).length + (part L Q).length ≤ L.length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have a := ih (fun y u => h y (List.mem_cons_of_mem _ u))
    have := h x List.mem_cons_self
    unfold part at *
    by_cases p : P x <;> by_cases q : Q x <;> simp only [List.filter_cons,p,q,decide_true,
      decide_false,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> first | exact (this p q).elim | omega

theorem Data.splits {b : Bands p} (a : Data b X Y) (q : Block Y id (r+1)) :
    (pass b (pass b X Y) (left Y r)).length + (pass b (pass b X Y) (right Y r)).length ≤
      (pass b X Y).length :=
  count_disjoint _ _ _ (fun _ h => a.disjoint q (pass_sub b h))

noncomputable def colored (X Y : List Nat) (c : Int) : Box :=
  ⟨part X (fun i => stable b Y i c),Y⟩

noncomputable def levels (X Y : List Nat) :=
  [colored b X Y b.top,colored b X Y (b.top-2),colored b X Y (b.top-4)]

theorem member {z : Box} :
    z ∈ levels b X Y ↔ z = colored b X Y b.top ∨ z = colored b X Y (b.top-2) ∨
      z = colored b X Y (b.top-4) := by simp [levels]

theorem Data.colors {b : Bands p} (a : Data b X Y) {z : Box} (h : z ∈ levels b X Y) :
    z.rows ⊆ X ∧ z.cols ⊆ Y ∧ z.safe p := by
  have all (c : Int) :
      (colored b X Y c).rows ⊆ X ∧ (colored b X Y c).cols ⊆ Y ∧ (colored b X Y c).safe p := by
    refine ⟨part_sub _,List.Subset.refl _,?_⟩
    intro i x j y t k h l g u
    obtain ⟨v,m⟩ := mem_part.mp x
    obtain ⟨w,n⟩ := mem_part.mp y
    exact a.safe _ v _ w t _ h _ g u ((m _ h).trans (n _ g).symm)
  rcases (member b).mp h with rfl|rfl|rfl <;> apply all

theorem Data.received {b : Bands p} (a : Data b X Y) (x : i ∈ X) (y : j ∈ Y)
    (done : ¬ mixed b Y i) : ∃ z ∈ levels b X Y, z.holds i j := by
  have e := stable_of b done y
  refine ⟨colored b X Y (b.w i j),?_,mem_part.mpr ⟨x,e⟩,y⟩
  rw [member]
  exact (a.three i x j y).imp (congrArg _) (Or.imp (congrArg _) (congrArg _))

theorem levels_weight (X Y : List Nat) :
    weight (levels b X Y) ≤ 3*(X.length+Y.length) := by
  have h (c : Int) : (colored b X Y c).dim ≤ X.length+Y.length :=
    Nat.add_le_add_right (List.length_filter_le _ _) _
  have := h b.top
  have := h (b.top-2)
  have := h (b.top-4)
  simp only [weight,levels,total]
  omega

end Planar.QBox
