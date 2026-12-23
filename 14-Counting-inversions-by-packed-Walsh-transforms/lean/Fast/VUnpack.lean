module

public import Fast.VSum

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- Locate the word of a record using its stable ordinal, then its field. -/
def atRecord : E :=
  let j := E.reg 34 / E.reg 13
  let i := E.reg 34 % E.reg 13
  (E.read 3 (4*(E.reg 33*E.reg 22)+j) / pow2 (i*E.reg 16)) % E.reg 18

def over : E := E.read 4 (.reg 33)+E.reg 23*E.reg 23
def corrected : E := over - ((over+E.reg 56-atRecord)%E.reg 56)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r t : Tape}
  {b d i j p n : ℕ} {xs : List ℕ}

theorem ordinal_bound (g : Tab.Grid a b 1 p) (hp : xs.Perm (List.range a.N))
    (hi : i < a.N) :
    value xs i/b < p ∧ seen (xs.take i) b (value xs i/b) < b := by
  have hl := hp.length_eq.trans List.length_range
  have hi' : i < xs.length := by omega
  have he := List.mem_range.mp (hp.mem_iff.mp (value_mem hi'))
  have hj := g.index he
  rw [mul_one] at hj
  have h := g.prefixLength hp hj (i+1)
  rw [seen_row,mul_one,snoc hi',seen_append,ite_eq_left rfl] at h
  exact ⟨hj,h⟩

theorem packed_read (h : Fits a q) (f : Setup a q r) (g : Tab.Grid a b 1 p)
    (hp : xs.Perm (List.range a.N)) (hc : Streams q v xs b (b*d) 1 p)
    (rb : r 22=b) (ht : ∀ j, j ≤ 23 ∨ 54 < j → t j=r j)
    (point : Point xs b i t) (hi : i < a.N) :
    Eval a.w a.s t v atRecord (piece (xs.take i) b d (value xs i/b) % baseC q.toSlice) := by
  let x := value xs i
  let j := x/b
  let l := seen (xs.take i) b j
  let ys := stripe q xs b (b*d) 1 j
  obtain ⟨hj,hl⟩ := ordinal_bound g hp hi
  have hy : ys.length=b := by unfold ys; rw [stripe_length g hp hj,mul_one]
  have hy' : Digits q.R ys := by
    have hd := line_digits (by decide : 0 < 1) (base_pos q.toSlice) xs b (b*d) j
    rw [one_mul] at hd
    exact fun y he => (hd y he).trans_le (base_le _)
  have il : l < ys.length := by rw [hy]; exact hl
  have en : j*b ≤ a.N := by
    have e := g.cover
    rw [mul_one] at e
    exact (Nat.mul_le_mul_right _ hj.le).trans e.le
  have ej : Eval a.w a.s t v (.reg 33) j :=
    .regEq point.key (a.small (hj.le.trans g.pn))
  have eb : Eval a.w a.s t v (.reg 22) b :=
    .regEq ((ht _ (by decide)).trans rb) (a.small g.bn)
  have el : Eval a.w a.s t v (.reg 34) l :=
    .regEq point.ordinal (a.small (hl.le.trans g.bn))
  have ew : Eval a.w a.s t v (.reg 13) q.B :=
    .regEq ((ht _ (by decide)).trans f.width) (h.small (q.elt_lt q.Bm).le)
  have ee : Eval a.w a.s t v (.reg 16) q.L :=
    .regEq ((ht _ (by decide)).trans f.length) (f.el (m:=v) h).word
  have er : Eval a.w a.s t v (.reg 18) q.R :=
    .regEq ((ht _ (by decide)).trans f.radixL) (h.small q.R_lt.le)
  have hs : place j b + l/q.B < a.s := by
    have := (Nat.div_le_self l q.B).trans (il.le.trans (hy.le.trans g.bn))
    unfold place Inv.Scale.s
    omega
  have eo := (evalPlace _ _ ej eb en).add (el.div ew q.Bp) (a.addr hs)
  have ha : v 3 (place j b+l/q.B) = get (q.B*q.L) (enc q.L ys) (l/q.B) := by
    rw [get_enc_packet hy']
    have el' := hc j hj
    rw [mul_one] at el'
    exact el' _ ((Nat.div_mul_le_self _ _).trans il.le)
  have em := eo.load hs ha (h.small ((get_lt _ _ _).trans
    (q.cap_lt (by rw [← q.Wrow]; omega))).le)
  have hshift : l%q.B*q.L ≤ a.K := by
    have e := Nat.mul_le_mul_right q.L (Nat.mod_lt l q.Bp).le
    rw [← q.Wrow] at e
    exact e.trans h.Wle
  have eoff := ((el.rem ew q.Bp).mul ee (a.small (hshift.trans a.kn.le))).pow (a.shift hshift)
  apply Eval.change ((em.div eoff (Nat.pow_pos (by decide))).rem er q.Rp)
  have e := field_get q.L q.B (enc q.L ys) (l/q.B) ⟨l%q.B,Nat.mod_lt _ q.Bp⟩
  simp only [Nat.mul_comm (l/q.B),Nat.div_add_mod,packed_value hy' il] at e
  exact e.trans (line_last hp hi _)

end Fast.Vec
