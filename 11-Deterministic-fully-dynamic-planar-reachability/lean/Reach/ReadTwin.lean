module
public import Reach.InPlacePair

@[expose] public section

/-! One flat word and one ordered pair at a time, advancing the input cursor towards the beginning. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def fetchBack (a : Nat) : Block := dec 8 8 ;; .load a 8

theorem read_back (g : Good w s lo M) (r : 12 ≤ lo) (a₀ : 9 ≤ a) (a₁ : a < lo)
    (p : M 8 = i+1) (l : 12 ≤ i) (h : i < lo) :
    ∃ N, Act w s lo 8 (fetchBack a) M N 2 ∧ N ptr = M ptr ∧ N 8 = i ∧
      N a = M i ∧ ∀ j, j ≠ 8 → j ≠ a → N j = M j := by
  have t := g.dec (by omega : 8 < lo) (by omega : 8 < lo) (by omega)
    (by have := g.slot h; omega)
  rw [p,Nat.add_sub_cancel] at t
  let U := put M 8 i
  have A := act_reg g (by decide : first ≤ 8) (Nat.le_refl _) (by omega) t
  have B := load_at w U a 8 i (M i) (g.slot a₁) (g.slot (by omega)) (g.slot h)
    (put_eq ..) (put_ne (by omega) ..)
  have C := act_reg A.ok (by decide : first ≤ 8) (by omega) a₁ B
  refine ⟨_,A.chain C,(move_ptr (by unfold first; omega : first ≤ a) ..).trans
    (move_ptr (by decide : first ≤ 8) ..),(put_ne (by omega) ..).trans (put_eq ..),
    put_eq ..,?_⟩
  exact fun j u v => (put_ne (Ne.symm v) ..).trans (put_ne (Ne.symm u) ..)

def twin := fetchBack 11 ;; fetchBack 10

theorem read_twin (g : Good w s lo M) (r : 12 ≤ lo)
    (p : M 8 = i+2) (l : 12 ≤ i) (h : i+2 ≤ lo) :
    ∃ N, Act w s lo 8 twin M N 4 ∧ N ptr = M ptr ∧ N 8 = i ∧
      N 10 = M i ∧ N 11 = M (i+1) ∧ ∀ j, j ≠ 8 → j ≠ 10 → j ≠ 11 → N j = M j := by
  obtain ⟨U,A,t,e,f,k⟩ := read_back (i:=i+1) (a:=11) g r (by decide) (by omega) p
    (by omega) (by omega)
  obtain ⟨V,B,u,q,m,y⟩ := read_back (a:=10) A.ok r (by decide) (by omega) e l (by omega)
  exact ⟨V,A.chain B,u.trans t,q,m.trans (k _ (by omega) (by omega)),
    (y _ (by decide) (by decide)).trans f,fun j a b c => (y j a b).trans (k j a c)⟩

theorem Act.low (h : Act w s lo a f M N t) (g : Good w s lo M) (v : a ≤ lo)
    {j} (k : j < a) (m : j ≠ ptr) : N j = M j :=
  h.kept k m (Nat.le_trans v g.floor)

theorem Act.flat {l : List Nat} (h : Act w s lo a f M N t) (g : Good w s lo M)
    (v : a ≤ lo) (d : ptr < D) (r : D+l.length ≤ a) (q : Flat M D l) : Flat N D l :=
  q.same (fun _ k u => h.low g v (by omega) (by omega))

end Reach.Word
