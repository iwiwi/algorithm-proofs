module

public import RangeMode.SweepZone

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Zone

def diff (z : Zone) (P : Prefixes) (h b k : Nat) := z.y P b k - z.y P h k
def cmp (z : Zone) (P : Prefixes) (g h b : Nat) :=
  (z.pivot P g b : Int) - z.pivot P g h

theorem iff_diff (z : Zone) (P : Prefixes) (g h b k : Nat) :
    z.v P g b k < z.v P g h k ↔ z.diff P h b k < z.cmp P g h b := by
  unfold v diff cmp; omega

def level (z : Zone) (P : Prefixes) (g h b : Nat) :=
  threshold z.d z.B (z.diff P h b) (z.cmp P g h b)
def base (z : Zone) := (z.cap+1)*z.s^2
def types (z : Zone) := z.base^z.s

def entry (z : Zone) (P : Prefixes) (l g h i : Nat) :=
  pair (z.s^2) ((z.row P l).picked g i) (z.level P g h (z.selectedRef P l g i))

def code (z : Zone) (P : Prefixes) (l g h : Nat) :=
  encode z.base z.s (z.entry P l g h)

theorem level_lt (z : Zone) (P : Prefixes) (g h b : Nat) : z.level P g h b < z.s^2 :=
  threshold_lt z.dp z.bp rfl

theorem entry_lt (z : Zone) (P : Prefixes) (l g h i : Nat) : z.entry P l g h i < z.base := by
  apply pair_lt _ (z.level_lt ..)
  have hv := (z.row P l).slot_lt g i
  rw [(z.same P l).2.2.1] at hv
  omega

theorem code_lt (z : Zone) (P : Prefixes) (l g h : Nat) : z.code P l g h < z.types :=
  encode_lt fun i _ => z.entry_lt P l g h i

def accepts (z : Zone) (P : Prefixes) (l h c i k : Nat) :=
  let a := lane z.base c i
  let slot := a/z.s^2
  let b := (z.row P l).ref i slot
  decide (slot < z.cap → bucket z.d z.B (z.diff P h b) k ≤ a%z.s^2)

def lookup (z : Zone) (P : Prefixes) (l h c k : Nat) :=
  decide (k < z.d) && (List.range z.s).all (fun i => z.accepts P l h c i k)

theorem accepts_iff {z : Zone} {i : Nat} (hi : i < z.s) (P : Prefixes) (l g h k : Nat) :
    z.accepts P l h (z.code P l g h) i k ↔
      ((z.row P l).picked g i < z.cap →
        bucket z.d z.B (z.diff P h (z.selectedRef P l g i)) k ≤
          z.level P g h (z.selectedRef P l g i)) := by
  have hr := read_lane (fun j (_ : j < z.s) => z.entry_lt P l g h j) hi
  simp only [accepts,code,hr,entry,pair_fst (z.level_lt ..),pair_snd (z.level_lt ..),decide_eq_true_eq]
  rfl

theorem lookup_iff (z : Zone) (P : Prefixes) (l g h k : Nat) :
    z.lookup P l h (z.code P l g h) k ↔
     k < z.d ∧ ∀ i < z.s, (z.row P l).picked g i < z.cap →
        bucket z.d z.B (z.diff P h (z.selectedRef P l g i)) k ≤
          z.level P g h (z.selectedRef P l g i) := by
  simp only [lookup,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun hi => accepts_iff hi P l g h k

theorem contains {z : Zone} {P : Prefixes} {l g h k : Nat}
    (hn : z.flip = false) (hp : z.a.b.Monotone P) (hk : k < z.d) (ha : z.a.b.active P g k) (hb : z.a.b.active P h k)
    (he : (z.a.graph P).edge g h k) (hf : z.a.free P g k) :
    z.patch P l g k = true ∨ z.lookup P l h (z.code P l g h) k = true := by
  by_cases hm : z.patch P l g k = true
  · exact Or.inl hm
  right
  apply (z.lookup_iff ..).mpr
  refine ⟨hk,?_⟩
  intro i hi hu
  have hv := ok_col hu
  have hg : g ≤ z.selectedRef P l g i := by
    simpa [left,right,hn] using! of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  apply pass hk
  apply (z.iff_diff ..).mp
  apply strict hn hp hk ha hb hg he
  apply Bool.eq_false_iff.mpr
  intro ht
  apply hm
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [touched,hu,hf,ht,left,right,hn]⟩

end Zone

end RangeMode.Sweep
