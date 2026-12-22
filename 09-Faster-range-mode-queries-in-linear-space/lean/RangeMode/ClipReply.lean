module

public import RangeMode.ClipOrder

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

theorem acc_read {v : Sift.Acc} {m : Mem} {n : Nat} (hm : Agrees (1+(1+n)) m v.record)
    (h : v.full.length ≤ n) : Sift.Acc.fetch m = v := by
  have hv := right_part hm
  have h₀ : (m 0).toNat = v.last := by rw [hm 0 (by omega)]; rfl
  have h₁ : (m 1).toNat = v.full.length := Packed.Plan.rec_len hv
  have he : (List.range v.full.length).map (fun i => (m (2+i)).toNat) = v.full := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    have := Packed.Plan.rec_elem hv h hi
    rwa [view,←Nat.add_assoc] at this
  rw [Sift.Acc.fetch,h₁,h₀,he]

namespace Panel

def one (z : Panel) := 1+(1+z.p.n)
def widthCodes (z : Panel) := z.codes*z.one
def widthRow (z : Panel) := z.p.size*z.widthCodes
def cells (z : Panel) := z.n*z.widthRow

def Map.transition {z : Panel} (a : z.Map) (i b c : Nat) :=
  Sift.Acc.fill z.p z.p.n (z.p.read b ++ a.take i c)

def Map.write {z : Panel} (a : z.Map) :=
  pack z.widthRow fun i => pack z.widthCodes fun b => pack z.one fun c =>
    (a.transition i b c).record

def lookup (z : Panel) (m : Mem) (i b c : Nat) :=
  Sift.Acc.fetch (view (view (view m (i*z.widthRow)) (b*z.widthCodes)) (c*z.one))

theorem reply_ok {z : Panel} {a : z.Map} {m : Mem} {i b c : Nat}
    (hm : Agrees z.cells m a.write) (hi : i < z.n) (hb : b < z.p.size) (hc : c < z.codes)
    (hu : (z.p.read b).length < z.p.a)
    (hr : Sift.Range z.p.n (z.p.read b ++ a.take i c)) :
    let v := z.lookup m i b c
    v.OK z.p ∧ v.text z.p = z.p.read b ++ a.take i c := by
  have hh : (z.p.read b ++ a.take i c).length < (z.p.n+1)*z.p.a := by
    have hv : (a.take i c).length ≤ z.p.n := by
      apply Nat.le_trans (List.length_filter_le ..)
      rw [List.length_range]; exact Nat.le_refl _
    have := Nat.le_mul_of_pos_right z.p.n z.p.ha
    rw [List.length_append,Nat.succ_mul]; omega
  obtain ⟨ho,he,hn⟩ := Sift.Acc.fill_ok hr hh
  have ha := acc_read (pack_at (pack_at (pack_at hm hi) hb) hc) hn
  change z.lookup m i b c = a.transition i b c at ha
  rw [ha]
  exact ⟨ho,he⟩

theorem add_ok {z : Panel} {a : z.Map} {S : Mask} {m v : Mem} {i j : Nat} {b : Sift.Acc}
    (hm : Agrees z.cells m a.write) (hv : Agrees (z.listWords S) v (z.writeList S))
    (hi : i < z.n) (hj : j < z.count S)
    (hb : b.OK z.p) (he : b.text z.p = a.before S i j) :
    let u := b.join (z.lookup m i b.last (z.fetch v j))
    u.OK z.p ∧ u.text z.p = a.before S i (j+1) := by
  rw [fetch_eq hv hj]
  have hh := a.sorted_before S i (j+1)
  rw [a.step,← he,Sift.Acc.text,List.append_assoc] at hh
  obtain ⟨ho,hu⟩ := reply_ok hm hi hb.last (z.encode_lt S j) hb.small
    (hh.sub (List.sublist_append_right ..))
  refine ⟨hb.join ho,?_⟩
  rw [Sift.Acc.join_text,hu,a.step,← he,Sift.Acc.text,List.append_assoc]

end Panel

end RangeMode.Clip
