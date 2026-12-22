module

public import RangeMode.ConcreteScan

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def finish :=
  bounds (R 1) (R 10) (R 2) ;;ₘ scanLoop true ;;ₘ
  bounds (R 11) (R 2) (R 1) ;;ₘ scanLoop false ;;ₘ set 0 (R 12)

theorem freq_bounded (A : List Nat) (l r x : Nat) : freq A l r x ≤ A.length :=
  Nat.le_trans (slice_count_bound _ _ _) List.count_le_length

theorem finish_spec {A : List Nat} {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {l u v z : Nat} (hl : l ≤ u) (hu : u ≤ v) (hv : v ≤ z) (hz : z ≤ A.length)
    (hp : l < z) {r b} (hn : r 0 = A.length)
    (h1 : r 1 = l) (h2 : r 2 = z) (h10 : r 10 = u) (h11 : r 11 = v)
    (h : Holds b r) (ho : Opt A u v b) :
    ∃ a, Exact A l z (a 0) ∧
      Exec (cap A.length) finish r m a m (20+148*((u-l)+(z-v))) := by
  let f := front (occ A.length m) A.length l u z b
  let p := back (occ A.length m) A.length l v z f.val
  have ht : b.freq ≤ A.length := Nat.le_trans ho.fits (freq_bounded A _ _ _)
  have eb : Exec (cap A.length) (bounds (R 1) (R 10) (R 2)) r m (loadBounds r l u z) m 3 := by
    refine Exec.seq (assign (z := l) ?_) (.seq (assign (z := u) ?_) (assign ?_))
    all_goals msimp
  obtain ⟨d,kd,sd,ed⟩ := front_scan hm hl (by omega) hz (loaded hn h) ht
  have kb := (load_keep r l u z).chain kd
  have hf : f.val.freq ≤ A.length := by
    have he := (front_run hm hl (show u ≤ z by omega) hz b).fits
    change f.val = b ∨ Fits _ f.val at he
    rcases he with he | he
    · rwa [he]
    · exact Nat.le_trans he (freq_bounded A _ _ _)
  have hd : Exec (cap A.length) (bounds (R 11) (R 2) (R 1)) d m (loadBounds d v z l) m 3 := by
    have h11' := (kb.eq 11).trans h11
    have h1' := (kb.eq 1).trans h1
    have h2' := (kb.eq 2).trans h2
    refine Exec.seq (assign (z := v) ?_) (.seq (assign (z := z) ?_) (assign ?_))
    all_goals msimp
  obtain ⟨a,_,sa,ea⟩ := back_scan hm (l := l) (by omega) hv hz (loaded ((kb.eq 0).trans hn) sd) hf
  obtain ⟨hop,hc⟩ := expand_spec hm hl hu hv hz ho
  change Opt A l z p.val at hop
  change 12+f.time+p.time ≤ _ at hc
  have hout : Exec (cap A.length) (set 0 (R 12)) a m (put a 0 p.val.key) m 1 :=
    assign ⟨trivial,sa.1⟩
  refine ⟨_,?_,(eb.seq (ed.seq (hd.seq (ea.seq hout)))).le ?_⟩
  · simpa only [put,ite_true] using hop.exact hp hz
  · change 3+(f.time+(3+(p.time+1))) ≤ _
    omega

end RangeMode.Concrete
