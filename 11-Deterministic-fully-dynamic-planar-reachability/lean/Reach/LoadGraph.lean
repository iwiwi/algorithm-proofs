module
public import Reach.ColdBoot

@[expose] public section

/-! Physical conversion of the RAM input. Includes allocation of the final size/list header and of the empty-list cell. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def load (D : Nat) :=
  coldHead D ;; make 9 zero zero ;; arrayLoad ;; make 9 3 9

def graph (n : Nat) (L : List (Nat × Nat)) := Alg.put (n,L)

structure Ready (w s D n : Nat) (M : Mem) (x : Data) : Prop where
  ok : Good w s (floorAt D n) M
  safe : Safe w M
  count : M 3 = n
  data : Stored (floorAt D n) M (M 9) x

theorem load_graph (d : 12 ≤ D) (h : floorAt D n + 6*L.length+4 < s) (t : s ≤ 2^w)
    (k : M 3 = n) (e : M 4 = L.length) (b : D+2*L.length ≤ floorAt D n)
    (v : Safe w M) (f : Flat M D (flatten L)) :
    ∃ N, Spent w s (load D) M N (23*L.length+24) ∧ Ready w s D n N (graph n L) ∧
      N ptr = floorAt D n + 6*L.length+4 := by
  have r : 12 ≤ floorAt D n := by unfold floorAt; omega
  obtain ⟨A,a,g,p,c,u,q,z⟩ := cold_head d (by omega) t k e b
  have zz : Stored (floorAt D n) A (A zero) (.atom 0) := by rw [g.zeroed]; exact .atom
  obtain ⟨B,B₀,p₀,x₀,y₀⟩ := act_make (a:=9) g (by decide) (by omega)
    (by unfold zero; omega) (by unfold zero; omega) (by decide) (by omega) zz zz
  have u₁ : B 4 = D := (y₀ 4 (by omega) (by decide) (by decide)).trans u
  have q₁ : B 8 = D+2*L.length := (y₀ 8 (by omega) (by decide) (by decide)).trans q
  have f₁ : Flat B D (flatten L) := f.same (by
    intro j l y; rw [flat_len] at y
    exact (y₀ _ (by omega) (by omega) (by unfold ptr; omega)).trans (z _ (by omega)))
  obtain ⟨C,C₀,p₁,x₁⟩ := array_load B₀.ok d b u₁ q₁ f₁ (by omega) x₀
  have c₁ : C 3 = n := (C₀.low B₀.ok (by omega) (by decide : 3 < 8) (by decide)).trans
    ((y₀ _ (by omega) (by decide) (by decide)).trans c)
  have z₁ : Stored (floorAt D n) C (C 3) (.atom n) := by rw [c₁]; exact .atom
  obtain ⟨N,N₀,p₂,x₂,y₂⟩ := act_make (a:=9) C₀.ok (by decide) (by omega)
    (by omega) (by omega) (by decide) (by omega) z₁ x₁
  have time := a.spent.join ((Spent.ofAct B₀).join ((Spent.ofAct C₀).join (Spent.ofAct N₀)))
  exact ⟨_,time.bump (by omega),⟨N₀.ok,time.safe v,(y₂ _ (by omega) (by decide) (by decide)).trans c₁,
    x₂⟩,by omega⟩

def loadInput (D : Nat) := shift D ;; load D

theorem load_input (d : 12 ≤ D) (A : List (Fin n × Fin n))
    (h : floorAt D n + 6*A.length+4 < s) (t : s ≤ 2^w) (b : D+2*A.length ≤ floorAt D n) :
    ∃ N, Spent w s (loadInput D) (input A) N (39*A.length+31) ∧
      Ready w s D n N (graph n (raw A)) ∧ N ptr = floorAt D n + 6*A.length+4 := by
  obtain ⟨f,k,e⟩ := input_flat A
  have b₀ : n < 2^w := by unfold floorAt at h; omega
  obtain ⟨U,q,z,y,w₀⟩ := shift_ready (D:=D) (by omega) e (by omega) t f
    (by rw [flat_len,raw_length])
  have v := q.safe (input_safe A b₀ (by omega))
  obtain ⟨N,l,j,p⟩ := load_graph d (by rw [raw_length]; omega) t (y.trans k)
    (by rw [raw_length,w₀]) (by rwa [raw_length]) v z
  rw [raw_length] at l p
  exact ⟨_,(q.join l).bump (by omega),j,p⟩

end Reach.Word
