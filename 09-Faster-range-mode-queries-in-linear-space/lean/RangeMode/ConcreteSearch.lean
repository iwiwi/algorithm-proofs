module

public import RangeMode.ConcreteDecide

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def searchLoop (one : Bool) :=
  loop (K 1) (R 17)
    (set 17 (R 17 / K 2) ;;ₘ set 18 (R 16 + R 17) ;;ₘ decideMid one)

def search (one : Bool) :=
  set 16 (K 0) ;;ₘ set 17 (K 4 * R 5) ;;ₘ searchLoop one

theorem binary {A : List Nat} {m : Tape} {g b L i j k}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) (one : Bool) {r : Tape} (ha : Aligned A.length g b L i j r)
    (hk : r 15 = k) {d lo : Nat}
    (hl : r 16 = lo) (hd : r 17 = 2^d) (hb : lo+2^d ≤ 8*A.length) :
    ∃ u, Keep 16 r u ∧
      u 16 = (Search.boundary (predicate A g b i L one k) d lo).val ∧
      Exec (cap A.length) (searchLoop one) r m u m (1+d*(10+4*L)) := by
  have hn := h.hn
  induction d generalizing lo r with
  | zero =>
    rw [Search.boundary,Nat.zero_mul]
    exact ⟨r,Keep.self _ _,hl,last (by unfold cap; msimp <;> omega)⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hd hb
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    let p := lo + 2^d
    let a := put r 17 (2^d)
    let v := put a 18 p
    have ka := (Keep.self r 16).edit 17 (2^d)
    have kv : Keep 16 r v := ka.edit 18 p
    have hv : v 17 = 2^d := by simp [v,a,put]
    have hv' : v 18 = p := by simp [v,put]
    obtain ⟨u,ku,hu,eu,ed⟩ := decide_spec h hm hi (ha.keep kv) hv' ((kv.eq 15).trans hk) one
    have kr := kv.chain ku
    have he : v 16 = lo := hl
    rw [he] at eu
    obtain ⟨z,kz,hz,ez⟩ := ih (ha.keep kr) ((kr.eq 15).trans hk) eu (hu.trans hv)
      (by dsimp [p]; split <;> omega)
    refine ⟨z,kr.chain kz,by rw [Search.boundary]; exact hz,?_⟩
    refine (again ?_ (Exec.seq (assign (z := 2^d) ?_)
      (.seq (assign (z := p) ?_) ed)) ez).le (by rw [Nat.succ_mul d]; omega)
    all_goals unfold cap; try dsimp [p]
    all_goals msimp <;> omega

theorem search_spec {A : List Nat} {m : Tape} {g b L i j k}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) (one : Bool) {r : Tape} (ha : Aligned A.length g b L i j r)
    (hk : r 15 = k) :
    ∃ u, Keep 16 r u ∧
      u 16 = (Search.boundary (predicate A g b i L one k) (g+2) 0).val ∧
      Exec (cap A.length) (search one) r m u m (Unary.selectTime g L) := by
  let v := put (put r 16 0) 17 (4*2^g)
  have hv : Keep 16 r v := ((Keep.self r _).edit 16 _).edit 17 _
  have hs := h.small.1
  have hn := h.hn
  have he : 2^(g+2) = 4*2^g := by rw [Nat.pow_add,Nat.mul_comm]
  have hd : v 17 = 2^(g+2) := by simp [v,put,he]
  obtain ⟨u,ku,hu,eu⟩ := binary h hm hi one (ha.keep hv) ((hv.eq 15).trans hk)
    (lo := 0) (by simp [v,put]) hd (by omega)
  have h5 := ha.basic.2.2.1
  refine ⟨u,hv.chain ku,hu,(Exec.seq (assign (z := 0) ?_)
    (.seq (assign (z := 4*2^g) ?_) eu)).le ?_⟩
  · unfold cap; msimp <;> omega
  · unfold cap; msimp <;> omega
  · have ht := Nat.mul_le_mul_left (g+2) (show 10+4*L ≤ 48+12*L by omega)
    unfold Unary.selectTime; omega

end RangeMode.Concrete
