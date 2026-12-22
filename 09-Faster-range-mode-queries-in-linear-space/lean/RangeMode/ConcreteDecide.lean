module

public import RangeMode.ConcreteRank

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def compare (one : Bool) :=
  cond (R 15) (if one then R 19 else R 18 - R 19) skip (set 16 (R 18))

def decideMid (one : Bool) :=
  cond (R 18) (K 2 * R 5) (decode ;;ₘ compare one) skip

def rowMem (A : List Nat) (g b i L : Nat) :=
  Unary.write (2^g) L (Interior.raw A g b i)

def predicate (A : List Nat) (g b i L : Nat) := Unary.passed (2^g) L (rowMem A g b i L)

theorem compare_spec {n : Nat} {r m : Tape} (one : Bool) {p k a}
    (hn : 0 < n) (hp : p ≤ 4*n) (ha : a ≤ p)
    (h1 : r 15 = k) (h2 : r 18 = p) (h3 : r 19 = a) :
    ∃ u, Keep 16 r u ∧ u 17 = r 17 ∧
      u 16 = (if k ≤ (if one then a else p-a) then r 16 else p) ∧
      Exec (cap n) (compare one) r m u m 2 := by
  by_cases h : k ≤ (if one then a else p-a)
  · rw [ite_eq_left h]
    refine ⟨r,Keep.self _ _,rfl,rfl,(takeYes ?_ .skip).le (by decide)⟩
    unfold cap
    cases one <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> msimp <;> omega
  · rw [ite_eq_right h]
    refine ⟨put r 16 p,(Keep.self r 16).edit 16 _,rfl,by simp [put],
      takeNo ?_ (assign (e := R 18) (z := p) ⟨trivial,h2⟩)⟩
    unfold cap
    cases one <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> msimp <;> omega

theorem decide_spec {A : List Nat} {m : Tape} {g b L i j p k}
    (h : Linear.Scale A.length g b L) (hm : Packed A g b L m)
    (hi : i < 2^g) {r : Tape} (ha : Aligned A.length g b L i j r)
    (hr : r 18 = p) (hk : r 15 = k) (one : Bool) :
    ∃ u, Keep 16 r u ∧ u 17 = r 17 ∧
      u 16 = (if (predicate A g b i L one k p).val then r 16 else p) ∧
      Exec (cap A.length) (decideMid one) r m u m (7+4*L) := by
  have hn := h.hn
  have hs := h.small.1
  have h5 := ha.basic.2.2.1
  unfold predicate Unary.passed
  split
  · rename_i hp
    refine ⟨r,Keep.self _ _,rfl,rfl,(takeNo ?_ .skip).le (by omega)⟩
    unfold cap
    msimp <;> omega
  · rename_i hp
    have hle := Nat.le_of_not_gt hp
    obtain ⟨v,kv,hv,ev⟩ := decode_spec h hm hi ha hr hle
    have hb := Unary.rank_bounds (2^g) (Interior.raw A g b i) p
    obtain ⟨u,ku,hu,eqn,eu⟩ := compare_spec (m := m) one hn (by omega) hb.1
      ((kv.eq 15).trans hk) ((kv.eq 18).trans hr) hv
    refine ⟨u,(kv.short (by decide : 16 ≤ 19)).chain ku,hu.trans (kv.eq 17),?_,
      (takeYes ?_ (ev.seq eu)).le (by omega)⟩
    · simp only [rowMem,Unary.readRank_eq (f := Interior.raw A g b i) h.hl hle
        (fun _ _ => rfl),eqn,kv.eq 16]
      cases one <;> simp
    · unfold cap
      msimp <;> omega

end RangeMode.Concrete
