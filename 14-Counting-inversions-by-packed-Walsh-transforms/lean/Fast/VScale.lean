module

public import Fast.VPeel

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

theorem multiply_packet (xs : List ℕ) (R B i c : ℕ) :
    pack R (packet B xs i)*c = pack R (packet B (xs.map (· * c)) i) := by
  rw [packet,packet,← List.map_drop,← List.map_take]
  generalize (xs.drop (i*B)).take B = ys
  induction ys with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [List.map_cons,pack,pack,add_mul,mul_assoc R,ih]

def startAddr : E := 4*(E.reg 27*E.reg 31)
def ptr : E := startAddr+curr
def enlarge : Code :=
  .repeat 40 (E.reg 31/E.reg 13+1) (.store 3 ptr (E.read 3 ptr*E.reg 56))
def shiftRows : Code :=
  .bind 31 (E.reg 22*E.reg 23) (.repeat 27 (.reg 24) enlarge)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b d p i j : ℕ} {xs : List ℕ}

theorem scaled_word (hw : d*baseC q.toSlice ≤ q.R) (hd : 0 < d)
    (xs : List ℕ) (b i j : ℕ) :
    pack q.R (packet q.B (row xs b d j) i)*baseC q.toSlice < q.U := by
  rw [multiply_packet,← line_first]
  have h : Digits q.R (stripe q xs b (b*d) d j) :=
    fun _ e => (line_digits hd (base_pos _) _ _ _ _ _ e).trans_le hw
  apply lt_trans _ q.Wcap
  rw [q.Wrow,mul_comm q.B,pow_mul]
  exact ((h.drop _).take _).pack_bound q.Rp (packet_le _ _ _)

theorem enlarge_run (h : Fits a q) (f : Setup a q r) (g : Tab.Grid a b d p)
    (hw : d*baseC q.toSlice ≤ q.R) (hj : j < p)
    (hp : xs.Perm (List.range a.N))
    (hs : r 31=b*d) (hx : r 56=baseC q.toSlice)
    (hc : Holds q.R q.B (m 3) (place j (b*d)) (row xs b d j)) :
    ∃ u, Run a.w a.s enlarge (put r 27 j) m u (80*(b*d)) ∧ Only 3 m u ∧
      Holds q.R q.B (u 3) (place j (b*d)) (stripe q xs b (b*d) d j) ∧
      ∀ i, i < p → i≠j → ∀ y, y ≤ b*d →
        u 3 (place i (b*d)+y)=m 3 (place i (b*d)+y) := by
  let v := place j (b*d)
  let r1 := put r 27 j
  let ys := row xs b d j
  have hl : ys.length=b*d := g.length hp hj
  have hv := Nat.div_le_self (b*d) q.B
  have he := g.size
  have el : Eval a.w a.s r1 m (.reg 31) (b*d) :=
    .regEq (by simp +decide [r1,hs]) (a.small he)
  have en := (el.div ((f.extend 27 j (by decide)).eb h) q.Bp).add .one
    (a.linear (by have := a.npos; omega))
  obtain ⟨u,ru,eu⟩ := write_vector (r0:=40) (b:=3) (d:=v) (a:=ptr)
    (f:=E.read 3 ptr*E.reg 56) (fun i => pack q.R (packet q.B ys i.val)*baseC q.toSlice)
    en (fun i z _ hz' => by
      have hi := Nat.le_of_lt_succ i.isLt
      have hi' := (Nat.le_div_iff_mul_le q.Bp).mp hi
      have hi'' : v+i.val < a.s := by
        have hh : v+b*d+1 < a.s := by simpa [v,loc] using g.zone.room hj
        omega
      have ej : Eval a.w a.s (put r1 40 i.val) z (.reg 27) j :=
        .regEq (by simp +decide [r1]) (a.small (hj.le.trans g.pn))
      have es : Eval a.w a.s (put r1 40 i.val) z (.reg 31) (b*d) :=
        .regEq (by simp +decide [r1,hs]) (a.small he)
      have ei : Eval a.w a.s (put r1 40 i.val) z curr i.val :=
        .regEq put_eq (a.small (by omega))
      have et := (evalPlace _ _ ej es ((Nat.mul_le_mul_right _ hj.le).trans g.cover.le)).add
        ei (a.addr hi'')
      have ec : Eval a.w a.s (put r1 40 i.val) z (.reg 56) (baseC q.toSlice) :=
        .regEq (by simp +decide [r1,hx]) (h.small ((base_le _).trans q.R_lt.le))
      have ew := scaled_word hw g.dp xs b i.val j
      have eg := Nat.le_mul_of_pos_right (pack q.R (packet q.B ys i.val)) (base_pos q.toSlice)
      exact ⟨et,hi'',(et.load hi'' (hz'.trans (hc i.val (by rw [hl]; exact hi')))
        (h.small (eg.trans ew.le))).mul ec (h.small ew.le)⟩)
    (c:=80*(b*d)) (by
      change 5+2+2*(b*d/q.B+1)+(b*d/q.B+1)*(7+10+1) ≤ _
      have := g.sp; omega)
  refine ⟨u,ru,eu.only,?_,?_⟩
  · intro i hi
    rw [stripe_length g hp hj] at hi
    have hi' := (Nat.le_div_iff_mul_le q.Bp).mpr hi
    have e := eu.atIndex ⟨i,Nat.lt_succ_of_le hi'⟩
    rw [stripe,line_first]
    exact e.trans (multiply_packet _ _ _ _ _)
  intro i _ ne y hy
  apply eu.kept
  have hh := g.zone.disjoint (Ne.symm ne) (Nat.le_refl _) hy
  simp only [loc,zero_add] at hh
  unfold v
  omega

end Fast.Vec
