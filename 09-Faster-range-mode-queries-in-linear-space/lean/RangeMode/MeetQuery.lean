module

public import RangeMode.MeetCharge

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def query (p : Shape) (a b : Mem) (f : Vec) : Work Nat :=
  let u := p.start a
  let x := p.circuit.run (p.wires a b) u.val (fun k => f (p.keyAt a k))
  ⟨p.keyAt a x.val,256+u.time+4*x.time⟩

theorem exact_item {p : Shape} {l r : Items} {s : Nat} {a b : Mem}
    (ha : Agrees p.words a (p.write l s)) (hb : Agrees p.words b (p.write r s))
    (hl : l.fits p) (f : Vec) {k : Nat} (hk : k < l.n) (hh : r.has (l.token k)) :
    f (l.key k) ≤ f (p.query a b f).val := by
  have hn := Nat.lt_of_lt_of_le hk hl.1
  have hp := pos_lt hn s l.token
  have hy := Sift.Circuit.exec_ok (link ha hb) (start_ok ha).1 (Nat.le_refl p.circuit.depth)
  have hu := (Sift.winner_ok (link ha hb).last hy (fun k => f (p.keyAt a k))).2
  rw [p.circuit.span _ (Nat.le_refl _)] at hu
  have hs := hu _ hp (Sift.Inputs.retained (l.live_eq s hl hk) p.depth
    (Items.input_hit s hl hk hh))
  have h₀ : p.keyAt a (p.pos s l.token k) = l.key k := by
    rw [keyAt,tailAt,left_part (right_part (right_part ha)) _ hp,Int.toNat_natCast,
      Items.inv_eq s hn]
  rw [h₀] at hs
  exact hs

theorem query_cost {p : Shape} {l r : Items} {s : Nat} {a b : Mem}
    (ha : Agrees p.words a (p.write l s)) (hb : Agrees p.words b (p.write r s))
    (hl : l.fits p) (f : Vec) :
    p.t*(p.query a b f).time ≤ 16384*p.quote l r s := by
  let x := p.wires a b
  let w := (p.start a).val
  let g := fun k => f (p.keyAt a k)
  let live := p.circuit.liveWords x w
  let ex := p.circuit.exec x w p.depth
  let y := Sift.winner (p.shape p.depth) x.last ex.val (p.n p.depth) g
  have ht : ex.time ≤ 16+384*p.depth+256*total p.depth live :=
    p.circuit.exec_time x w (Nat.le_refl p.depth)
  have hlive : p.t*total (p.depth+1) live ≤ total (p.depth+1) (p.price l r s) := by
    rw [← total_scale]
    exact total_le (fun _ hi => step_cost ha hb hl (Nat.le_of_lt_succ hi))
  have hw := (Sift.winner_ok (link ha hb).last
    (p.circuit.exec_ok (link ha hb) (start_ok ha).1 (Nat.le_refl p.circuit.depth)) g).1
  rw [p.circuit.span _ (Nat.le_refl _)] at hw
  change y.time = 128*live p.depth+4+2176*weight p.P ((l.input r p s).keep p.depth) at hw
  have hf : weight p.P ((l.input r p s).keep p.depth) ≤ l.hits r p s p.r :=
    Items.kept s hl (Nat.lt_succ_self p.r)
  have hu := (start_ok ha).2
  have hv : (p.query a b f).time ≤ 2048*(1+p.depth+p.room) +
      1024*total (p.depth+1) live + 8704*l.hits r p s p.r := by
    change 256+(p.start a).time+4*(64+ex.time+y.time) ≤ _
    rw [total]; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ hv)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p.t 2048,Nat.mul_left_comm p.t 1024,
    Nat.mul_left_comm p.t 8704,Nat.mul_comm p.t (1+p.depth+p.room),quote]
  have := p.flat; omega

end Shape

end RangeMode.Meet
