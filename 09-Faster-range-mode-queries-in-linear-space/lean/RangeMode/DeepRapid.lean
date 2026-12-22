module

public import RangeMode.DeepWindow

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Frame

structure Profiles (b : Frame) (B : Nat) (P : Prefixes) extends b.Monotone P where
  growth : ∀ i j, i ≤ j → total b.p.D (fun k => P k j-P k i) ≤ (j-i)*B
  mass : total b.p.D (fun k => P k b.Q) ≤ b.Q*B
  tail : ∀ k i, b.Q ≤ i → P k i = P k b.Q
  pad : ∀ k i, b.p.D ≤ k → P k i = 0

def rapid (b : Frame) (P : Prefixes) (g : Nat) : Mask := fun k => !(b.active P g k)
def menus (b : Frame) (B : Nat) (P : Prefixes) : Mem :=
  pack B (fun g r => whereAt b.p.D (b.rapid P g) r)

theorem rapid_size {b : Frame} {B : Nat} {P : Prefixes} (h : b.Profiles B P) (g : Nat) :
    weight b.p.D (b.rapid P g) ≤ B := by
  have hg := h.growth (g*b.M) ((g+1)*b.M)
    (Nat.mul_le_mul_right b.M (Nat.le_succ g))
  rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hg
  apply Nat.le_of_mul_le_mul_left _ b.hm
  apply Nat.le_trans _ hg
  rw [weight,← total_scale]
  apply total_le
  intro k _
  simp only [bit,rapid,active,Nat.succ_mul g,Bool.not_eq_true',decide_eq_false_iff_not]
  split
  · rw [Nat.mul_one]; omega
  · rw [Nat.mul_zero]; omega

def menuGet (b : Frame) (B : Nat) (mem : Mem) (i r : Nat) :=
  (view mem (b.anchor i*B) r).toNat

theorem menu_correct {b : Frame} {P : Prefixes} {B i : Nat} {mem : Mem}
    (he : b.Enabled) (h : b.Profiles B P)
    (hm : Agrees (b.p.G*B) mem (b.menus B P)) (hi : i < b.Q) :
    (∀ r < B, b.menuGet B mem i r < b.p.D) ∧
    (∀ k < b.p.D, b.active P (b.anchor i) k = false → ∃ r < B, b.menuGet B mem i r = k) := by
  have hx (r : Nat) (hr : r < B) :
      b.menuGet B mem i r = whereAt b.p.D (b.rapid P (b.anchor i)) r := by
    rw [menuGet,pack_at hm (anchor_lt hi) r hr]; rfl
  constructor
  · intro r hr; rw [hx r hr]; exact (Directory.champion_spec he.pos _).1
  · intro k hk hn
    have hs : b.rapid P (b.anchor i) k := by simp [rapid,hn]
    have hr := Nat.lt_of_lt_of_le (weight_strict hk hs) (rapid_size h (b.anchor i))
    exact ⟨_,hr,(hx _ hr).trans (whereAt_ok hk hs)⟩

def contestSize (b : Frame) (B : Nat) := b.p.G*B+b.windowCells
def contest (b : Frame) (B : Nat) (P : Prefixes) :=
  append (b.p.G*B) (b.menus B P) (b.windowImage P)

def candidate (b : Frame) (B : Nat) (P : Prefixes) (mem : Mem) (i j r : Nat) : Work Nat :=
  if r < B then ⟨b.menuGet B mem i r,32⟩ else
  if r < B+B then ⟨b.menuGet B mem j (r-B),32⟩ else
  b.pick P (view mem (b.p.G*B)) i j (r-(B+B))

def elect (b : Frame) (B : Nat) (P : Prefixes) (mem : Mem) (i j : Nat) : Work Nat :=
  let f := b.candidate B P mem i j
  let n := B+B+4
  let u := Directory.champion (fun r => score P i j (f r).val) n
  ⟨(f u).val,128+total n (fun r => 1024+(f r).time)⟩

def highTime (b : Frame) (B : Nat) := 128+2*B*1056+4*(1088+b.selectTime)

theorem elect_time {b : Frame} {P : Prefixes} {B i j : Nat} {mem : Mem}
    (he : b.Enabled) (h : b.Profiles B P)
    (hm : Agrees (b.contestSize B) mem (b.contest B P)) (hij : i ≤ j) (hj : j < b.Q) :
    (b.elect B P mem i j).time ≤ b.highTime B := by
  let f := fun r => 1024+(b.candidate B P mem i j r).time
  have hl : total (B+B) f ≤ (B+B)*1056 := by
    apply total_bound; intro r _
    unfold f candidate; split <;> exact Nat.le_refl _
  have hu : total 4 (fun r => f (B+B+r)) ≤ 4*(1088+b.selectTime) := by
    apply total_bound; intro r hr
    have hh := (pick_spec he h.toMonotone hij hj (right_part hm) hr).1
    simp only [f,candidate,ite_eq_right (by omega : ¬B+B+r < B),
      ite_eq_right (by omega : ¬B+B+r < B+B),Nat.add_sub_cancel_left]
    omega
  change 128+total (B+B+4) f ≤ _
  rw [Mix.total_plus,highTime,Nat.two_mul]
  omega

def Wins (b : Frame) (P : Prefixes) (i j z : Nat) :=
  z < b.p.D ∧ ∀ k < b.p.D, score P i j k ≤ score P i j z

theorem elect_spec {b : Frame} {P : Prefixes} {B i j : Nat} {mem : Mem}
    (he : b.Enabled) (h : b.Profiles B P)
    (hm : Agrees (b.contestSize B) mem (b.contest B P)) (hij : i ≤ j) (hj : j < b.Q) :
    b.Wins P i j (b.elect B P mem i j).val := by
  let f := b.candidate B P mem i j
  let v := (b.elect B P mem i j).val
  obtain ⟨hl,sl⟩ := menu_correct he h (left_part hm) (Nat.lt_of_le_of_lt hij hj)
  obtain ⟨hr,sr⟩ := menu_correct he h (left_part hm) hj
  obtain ⟨ha,hv⟩ := Directory.champion_spec (by omega : 0 < B+B+4)
    (fun r => score P i j (f r).val)
  have hc (r : Nat) (h : r < B+B+4) : score P i j (f r).val ≤ score P i j v := hv r h
  constructor
  · suffices ∀ r < B+B+4, (f r).val < b.p.D from this _ ha
    intro r hu
    dsimp only [f,candidate]
    split
    · exact hl _ (by assumption)
    split
    · exact hr _ (by omega)
    exact (pick_spec he h.toMonotone hij hj (right_part hm) (by omega : r-(B+B) < 4)).2.1
  let z := Directory.champion (score P i j) b.p.D
  obtain ⟨hz,ht⟩ := Directory.champion_spec he.pos (score P i j)
  suffices score P i j z ≤ score P i j v from fun k hk => Nat.le_trans (ht k hk) this
  cases el : b.active P (b.anchor i) z with
  | false =>
    obtain ⟨r,hh,heq⟩ := sl z hz el
    simpa only [f,candidate,ite_eq_left hh,heq] using hc r (by omega)
  | true =>
    cases er : b.active P (b.anchor j) z with
    | false =>
      obtain ⟨r,hh,heq⟩ := sr z hz er
      simpa only [f,candidate,ite_eq_right (by omega : ¬B+r < B),
        ite_eq_left (by omega : B+r < B+B),Nat.add_sub_cancel_left,heq] using hc (B+r) (by omega)
    | true =>
      have hg : b.good P i j z := Bool.and_eq_true_iff.mpr ⟨el,er⟩
      obtain ⟨r,hh,heq⟩ := try_four he h.toMonotone hij hj (right_part hm) hz hg ht
      apply Nat.le_trans heq
      simpa only [f,candidate,ite_eq_right (by omega : ¬B+B+r < B),
        ite_eq_right (by omega : ¬B+B+r < B+B),Nat.add_sub_cancel_left] using hc (B+B+r) (by omega)

end Frame

end RangeMode.Deep
