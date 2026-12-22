module

public import RangeMode.CrossForecast

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Spec

def box (s : Spec) (x y : Strip) (f : Point → Point → Nat) :=
  total s.w (fun i => total s.w (fun j => f (x i) (y j)))

def defects (s : Spec) (z t : Nat) (x y : Strip) :=
  s.box x y (fun a b => bit (rare a b)) + s.box x y (s.risk z t)

def unit (s : Spec) (x y : Strip) (a : Nat) :=
  readout (x (a/s.w)) (y (a%s.w))

def review (s : Spec) (x y : Strip) :=
  let a := Directory.champion (fun i => (s.unit x y i).freq) (s.w*s.w)
  s.unit x y a

def offer (s : Spec) (z h : Nat) (x y : Nat → Tag) :=
  let f := fun i => s.predict z h (x (i/s.w)) (y (i%s.w))
  let p := Directory.champion f (s.w*s.w)
  (p,f p)

def bid (s : Spec) (z t : Nat) (x y : Strip) :=
  s.offer z (s.code z t) (s.tag z ∘ x) (s.tag z ∘ y)

def Short (s : Spec) (t : Nat) (x y : Strip) :=
  ∀ i < s.w, ∀ j < s.w,
    ¬((x i).hot || (y j).hot) → (readout (x i) (y j)).freq ≤ t+s.U

def Survey (s : Spec) (t : Nat) (x y : Strip) (b : Fringe.Best) :=
  (∃ i < s.w, ∃ j < s.w, b = readout (x i) (y j)) ∧
  ∀ i < s.w, ∀ j < s.w, (readout (x i) (y j)).freq ≤ max t b.freq

theorem review_ok (s : Spec) (x y : Strip) (t : Nat) : s.Survey t x y (s.review x y) := by
  let p := Directory.champion (fun i => (s.unit x y i).freq) (s.w*s.w)
  obtain ⟨hp,hv⟩ := Directory.champion_spec (Nat.mul_pos s.hw s.hw)
    (fun i => (s.unit x y i).freq)
  refine ⟨⟨p/s.w,(Nat.div_lt_iff_lt_mul s.hw).mpr hp,p%s.w,Nat.mod_lt _ s.hw,rfl⟩,?_⟩
  intro i hi j hj
  have he := hv (pair s.w i j) (pair_lt hi hj)
  rw [unit,pair_fst hj,pair_snd hj] at he
  exact Nat.le_trans he (Nat.le_max_right _ _)

theorem bid_ok (s : Spec) (z t : Nat) (x y : Strip) :
    let a := s.bid z t x y
    a.1/s.w < s.w ∧ a.1%s.w < s.w ∧
    s.guess z t (x (a.1/s.w)) (y (a.1%s.w)) = a.2 ∧
    ∀ i < s.w, ∀ j < s.w, s.guess z t (x i) (y j) ≤ a.2 := by
  intro a
  let f := fun i => s.guess z t (x (i/s.w)) (y (i%s.w))
  obtain ⟨hp,hv⟩ := Directory.champion_spec (Nat.mul_pos s.hw s.hw) f
  refine ⟨(Nat.div_lt_iff_lt_mul s.hw).mpr hp,Nat.mod_lt _ s.hw,rfl,?_⟩
  intro i hi j hj
  have he := hv (pair s.w i j) (pair_lt hi hj)
  dsimp only [f] at he
  rw [pair_fst hj,pair_snd hj] at he
  exact he

/-- A failed exact check opens just these two chunks. The charge
includes the table lookup, reading both full records, and every
load and test in the optional quadratic scan. -/
def accept (s : Spec) (t d : Nat) (x y : Point) : Prop :=
  d = 0 ∨ (d ≤ s.U ∧ x.id = y.id ∧ y.rank = x.rank+t+d)

instance (s : Spec) (t d : Nat) (x y : Point) : Decidable (s.accept t d x y) := by
  unfold accept; infer_instance

def inspect (s : Spec) (t : Nat) (a : Nat × Nat) (x y : Strip) : Work Fringe.Best :=
  let b := x (a.1/s.w)
  let c := y (a.1%s.w)
  if s.accept t a.2 b c then ⟨readout b c,512⟩
  else ⟨s.review x y,512+512*(s.w*s.w)⟩

theorem accepted {s : Spec} {t z : Nat} {x y : Strip} (hc : s.Short t x y)
    {a : Nat × Nat} (ha : a = s.bid z t x y)
    (h : s.accept t a.2 (x (a.1/s.w)) (y (a.1%s.w))) :
    s.Survey t x y (readout (x (a.1/s.w)) (y (a.1%s.w))) := by
  have hb := s.bid_ok z t x y
  rw [← ha] at hb
  obtain ⟨hi,hj,_,hv⟩ := hb
  refine ⟨⟨_,hi,_,hj,rfl⟩,?_⟩
  intro i hi' j hj'
  by_cases hh : t < (readout (x i) (y j)).freq
  · have he := estimate (z := z) (hc _ hi' _ hj') hh
    have := hv i hi' j hj'
    rcases h with h0 | ⟨_,h1,h2⟩
    · omega
    · have hn : (readout (x (a.1/s.w)) (y (a.1%s.w))).freq = t+a.2 := by
        simp only [readout,ite_eq_left h1]; omega
      omega
  · omega

theorem refused {s : Spec} {t z : Nat} {x y : Strip}
    {a : Nat × Nat} (ha : a = s.bid z t x y)
    (hn : ¬s.accept t a.2 (x (a.1/s.w)) (y (a.1%s.w))) :
    1 ≤ s.defects z t x y := by
  have hb := s.bid_ok z t x y
  rw [← ha] at hb
  obtain ⟨hi,hj,hv,_⟩ := hb
  have hh (f : Point → Point → Nat) :
      f (x (a.1/s.w)) (y (a.1%s.w)) ≤ s.box x y f :=
    Nat.le_trans (one_term hj (fun j => f (x (a.1/s.w)) (y j)))
      (one_term hi (fun i => total s.w (fun j => f (x i) (y j))))
  apply Nat.le_trans _ (Nat.add_le_add (hh (fun b c => bit (rare b c))) (hh (s.risk z t)))
  unfold accept at hn
  apply charged_pair
  · omega
  · omega

theorem inspect_spec {s : Spec} {z t : Nat} {x y : Strip} (hc : s.Short t x y)
    {a : Nat × Nat} (ha : a = s.bid z t x y) :
    let out := s.inspect t a x y
    s.Survey t x y out.val ∧ out.time ≤ 512+512*(s.w*s.w)*s.defects z t x y := by
  unfold inspect; dsimp only; split
  · exact ⟨accepted hc ha (by assumption),Nat.le_add_right _ _⟩
  · rename_i hn
    refine ⟨s.review_ok _ _ _,Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (refused ha hn)) _⟩

theorem box_rate {s : Spec} {t : Nat} {x y : Strip}
    (ha : ∀ i < s.w, (x i).id ≤ s.C ∧ (x i).rank+t+s.U ≤ s.C)
    (hb : ∀ j < s.w, (y j).id ≤ s.C ∧ (y j).rank ≤ s.C) :
    total s.N (fun z => s.box x y (s.risk z t)) ≤ s.w*(s.w*((s.U+2)*(14*s.C))) := by
  unfold box
  rw [total_flip]
  apply total_bound; intro i hi
  rw [total_flip]
  apply total_bound; intro j hj
  exact risk_rate (ha i hi).1 (hb j hj).1 (ha i hi).2 (hb j hj).2

end Spec

end RangeMode.Cross
