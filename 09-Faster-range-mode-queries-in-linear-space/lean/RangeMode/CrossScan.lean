module

public import RangeMode.CrossMass

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Spec
open Fringe

def Padded (s : Spec) (z : Nat) (x : Strip) (m : Mem) :=
  ∀ i < s.B, m i = ((s.bundle z (s.sliceAt x i) : Nat) : Int)

structure Sorted (s : Spec) (x : Strip) : Prop where
  order : Ordered s.m x
  sparse : s.w*s.w*countHot s.m x ≤ s.B

structure Test (s : Spec) (t : Nat) (x y : Strip) (value : Vec) : Prop where
  valid : ∀ i < s.m, ∀ j < s.m, Fits value (readout (x i) (y j))
  short : ∀ i < s.m, ∀ j < s.m, ¬((x i).hot || (y j).hot) →
    (readout (x i) (y j)).freq ≤ t+s.U

def roundAt (s : Spec) (t z : Nat) (x y : Strip) (tab a b : Mem) (k : Nat) : Work Best :=
  let p := s.pos x y k
  if s.live p then
    let d := s.peek tab (s.code z t) (a p.1).toNat (b p.2).toNat
    s.inspect t d (s.sliceAt x p.1) (s.sliceAt y p.2)
  else ⟨⟨0,0⟩,4⟩

def allowance (s : Spec) (z t : Nat) (x y : Strip) (k : Nat) :=
  512+512*(s.w*s.w)*(s.hotStep x y k+s.loss z t x y k)

theorem round_spec {s : Spec} {z t k : Nat} {x y : Strip} {v : Vec} {tab a b : Mem}
    (h : s.Test t x y v) (hm : Agrees s.tabSize tab (s.tab z))
    (ha : s.Padded z x a) (hb : s.Padded z y b) :
    let p := s.pos x y k
    let out := s.roundAt t z x y tab a b k
    Fits v out.val ∧ out.time ≤ s.allowance z t x y k ∧
    (s.live p → s.Survey t (s.sliceAt x p.1) (s.sliceAt y p.2) out.val) := by
  by_cases hp : s.live (s.pos x y k)
  · obtain ⟨hi,hj⟩ := of_decide_eq_true hp
    have hs : s.Short t (s.sliceAt x (s.pos x y k).1) (s.sliceAt y (s.pos x y k).2) :=
      fun _ hu _ hv => h.short _ (pair_lt hi hu) _ (pair_lt hj hv)
    simp only [roundAt,hp,ha _ hi,hb _ hj,Int.toNat_natCast,peek_ok hm,ite_true,
      allowance,hotStep,loss,visit,pieces]
    obtain ⟨he,ht⟩ := inspect_spec (z := z) hs rfl
    obtain ⟨i,hu,j,hv,hx⟩ := he.1
    exact ⟨hx.symm ▸ h.valid _ (pair_lt hi hu) _ (pair_lt hj hv),ht,fun _ => he⟩
  · simp [roundAt,hp,allowance,hotStep,loss,visit,Fits]

def merge (s : Spec) (t z : Nat) (x y : Strip) (tab a b : Mem) : Work Best :=
  let f := s.roundAt t z x y tab a b
  let i := Directory.champion (fun k => (f k).val.freq) s.span
  ⟨(f i).val,64+total s.span (fun k => 512+(f k).time)⟩

theorem scan_time {s : Spec} {z t : Nat} {x y : Strip} {v : Vec} {tab a b : Mem}
    (h : s.Test t x y v) (hx : s.Sorted x) (hy : s.Sorted y)
    (hm : Agrees s.tabSize tab (s.tab z)) (ha : s.Padded z x a) (hb : s.Padded z y b)
    (hl : s.w*s.w*s.faults z t x y ≤ s.B) :
    (s.merge t z x y tab a b).time ≤ 4096*s.B := by
  have ht : total s.span (fun k => 512+(s.roundAt t z x y tab a b k).time) ≤
      total s.span (fun k => 1024+512*(s.w*s.w)*(s.hotStep x y k+s.loss z t x y k)) := by
    apply total_le
    intro k _
    have hh := (round_spec (k := k) h hm ha hb).2.1
    unfold allowance at hh; omega
  rw [total_add _ (fun _ => 1024),total_const,total_scale,total_add _ (s.hotStep x y),
    Nat.mul_assoc 512,Nat.mul_add (s.w*s.w)] at ht
  have hu := Nat.mul_le_mul_left (s.w*s.w) (hot_sum hx.order hy.order)
  rw [Nat.mul_add] at hu
  have := hx.sparse
  have := hy.sparse
  have := s.hb
  unfold faults at hl
  dsimp only [merge]
  unfold span at *
  omega

theorem scan_spec {s : Spec} {z t : Nat} {x y : Strip} {v : Vec} {tab a b : Mem}
    (h : s.Test t x y v) (hx : s.Sorted x) (hy : s.Sorted y)
    (hm : Agrees s.tabSize tab (s.tab z)) (ha : s.Padded z x a) (hb : s.Padded z y b) :
    let out := s.merge t z x y tab a b
    Fits v out.val ∧
      ∀ i < s.m, ∀ j < s.m, (readout (x i) (y j)).freq ≤ max t out.val.freq := by
  let f := s.roundAt t z x y tab a b
  let d := Directory.champion (fun k => (f k).val.freq) s.span
  have hp : 0 < s.span := by have := s.hb; unfold span; omega
  have hu := (Directory.champion_spec hp (fun k => (f k).val.freq)).2
  refine ⟨(round_spec (k := d) h hm ha hb).1,?_⟩
  intro i hi j hj
  by_cases he : (x i).id = (y j).id
  · have hl : i/s.w < s.B := (Nat.div_lt_iff_lt_mul s.hw).mpr hi
    have hr : j/s.w < s.B := (Nat.div_lt_iff_lt_mul s.hw).mpr hj
    have hh : (s.sliceAt x (i/s.w) (i%s.w)).id = (s.sliceAt y (j/s.w) (j%s.w)).id := by
      rw [sliceAt,sliceAt,Rule.pair_eta,Rule.pair_eta]; exact he
    obtain ⟨hk,hs⟩ := crosses hx.order hy.order hl hr (Nat.mod_lt i s.hw) (Nat.mod_lt j s.hw) hh
    have hv := (round_spec (k := i/s.w+j/s.w) h hm ha hb).2.2
    rw [hs] at hv
    have hh' := (hv (decide_eq_true ⟨hl,hr⟩)).2 _ (Nat.mod_lt i s.hw) _ (Nat.mod_lt j s.hw)
    dsimp only [sliceAt] at hh'
    rw [Rule.pair_eta,Rule.pair_eta] at hh'
    have h1 : (f (i/s.w+j/s.w)).val.freq ≤ (f d).val.freq := hu _ hk
    apply Nat.le_trans hh'
    change max t (f (i/s.w+j/s.w)).val.freq ≤ max t (f d).val.freq
    omega
  · simp [readout,he]

end Spec

end RangeMode.Cross
