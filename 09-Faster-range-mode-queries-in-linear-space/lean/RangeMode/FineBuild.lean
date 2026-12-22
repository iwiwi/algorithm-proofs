module

public import RangeMode.FineRecord

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def base := K 6*R 0 + R 8*R 6*K 3
def start := set 9 base ;;ₘ set 13 (K 0) ;;ₘ set 14 (K 0) ;;ₘ set 16 (R 8*R 6)
def commit := write (R 9+K 2*R 6) (R 13) ;;ₘ set 8 (R 8+K 1)
def one := start ;;ₘ sweep ;;ₘ commit
def allRows := set 8 (K 0) ;;ₘ loop (R 8) (R 7) one

variable {A : List Nat} {B Q i : Nat} {r m : Tape}

theorem buildOne (h : Shape A.length B Q) (hi : i<Q)
    (hm : Positions.Correct A (occ A.length m))
    (h0 : r 0=A.length) (h6 : r 6=B) (h8 : r 8=i) :
    ∃ u v, Keep 8 r u ∧ u 8=i+1 ∧ Keep (addr A.length B i) m v ∧
      Ready A (i*B) (addr A.length B i) B v ∧
      Exec (cap A.length) one r m u v (7+8*A.length) := by
  let p := addr A.length B i
  obtain ⟨hl,hp,ht,hb,hq⟩ := shape_bound h hi
  rw [addr_step] at hp
  have hn := h.pos
  have hh : p=6*A.length+i*B*3 := rfl
  have h₁ : p+2*B≤12*A.length := by unfold p; omega
  let a := put (put (put (put r 9 p) 13 0) 14 0) 16 (i*B)
  have ka : Keep 9 r a := ((((Keep.self _ _).edit 9 _).edit 13 _).edit 14 _).edit 16 _
  have ea : Exec (cap A.length) start r m a m 4 := by
    unfold start base
    refine .seq (assign (z:=p) ?_) (.seq (assign (z:=0) ?_) (.seq (assign (z:=0) ?_) (assign ?_)))
    all_goals unfold cap; msimp <;> omega
  obtain ⟨b,v,hs,es⟩ := sweep_spec (s:=i*B) (by unfold p; omega) h₁ hm
    ((ka.eq 0).trans h0) ((ka.eq 6).trans h6)
    (by simp [a,put]) (by simp [a,put]) (by simp [a,put]) (by simp [a,put])
  have kb := ka.chain hs.kr
  have e9 : b 9=p := by rw [hs.kr.eq 9]; simp [a,put]
  have e6 := (kb.eq 6).trans h6
  have e8 := (kb.eq 8).trans h8
  have e13 := hs.h13
  let w := put v (p+2*B) (peak A (i*B) A.length)
  have ec : Exec (cap A.length) commit b v (put b 8 (i+1)) w 2 := by
    refine .seq (store (i:=p+2*B) ?_) (assign ?_)
    all_goals unfold cap; msimp <;> omega
  refine ⟨_,w,(kb.short (by decide : 8≤9)).edit 8 _,by simp [put],
    hs.km.edit _ _ (by omega),⟨?_,by simp [w,put,p]⟩,
    (ea.seq (es.seq ec)).le (by omega)⟩
  intro f hf hx
  change Rise A _ _ (w (p+f))
  rw [show w (p+f)=v (p+f) by simp [w,put,Nat.ne_of_lt hf]]
  exact hs.fill _ hf hx

theorem buildAll (h : Shape A.length B Q)
    (hm : Positions.Correct A (occ A.length m)) (hw : m (5*A.length)=B)
    (h0 : r 0=A.length) (h6 : r 6=B) (h7 : r 7=Q) :
    ∃ u v, Keep 8 r u ∧ Book A B Q v ∧
      Exec (cap A.length) allRows r m u v (2+Q*(8+8*A.length)) := by
  let I := fun i a b => Keep 8 r a ∧ a 8=i ∧ Positions.Correct A (occ A.length b) ∧
    b (5*A.length)=B ∧ ∀ k<i, Ready A (k*B) (addr A.length B k) B b
  have step : ∀ i, 0≤i → i<Q → ∀ a b, I i a b →
      ∃ u v, I (i+1) u v ∧ Exec (cap A.length) one a b u v (7+8*A.length) := by
    intro i _ hi a b ha
    obtain ⟨ka,h8,hp,he,hr⟩ := ha
    obtain ⟨u,v,ku,hu,kv,hv,e⟩ := buildOne h hi hp ((ka.eq 0).trans h0)
      ((ka.eq 6).trans h6) h8
    have := (shape_bound h hi).1
    have hn := h.pos
    refine ⟨u,v,⟨ka.chain ku,hu,pos_keep hp kv (by omega),
      (kv _ (by omega)).trans he,?_⟩,e⟩
    intro k hk
    by_cases eq : k=i
    · subst k; exact hv
    apply (hr k (by omega)).keep kv
    have hl := Nat.mul_le_mul_right B (show k+1≤i by omega)
    rw [Nat.succ_mul] at hl
    have := h.bp
    unfold addr; omega
  obtain ⟨u,v,⟨ku,_,h₁,h₂,h₃⟩,e⟩ := repeatTo (x:=R 8) (y:=R 7) I (Nat.zero_le Q)
    (fun _ _ _ _ _ h => ⟨⟨trivial,h.2.1⟩,⟨trivial,(h.1.eq 7).trans h7⟩⟩) step
    (r:=put r 8 0) (m:=m) ⟨(Keep.self _ _).edit 8 _,by simp [put],hm,hw,by simp⟩
  refine ⟨u,v,ku,⟨h₁,h₂,h₃⟩,(Exec.seq (assign (z:=0) ?_) e).le ?_⟩
  · have := h.pos; unfold cap; msimp <;> omega
  simp only [Nat.sub_zero,show ∀ x : Nat, 1+(7+x)=8+x by intro; omega]; omega

end RangeMode.Fine
