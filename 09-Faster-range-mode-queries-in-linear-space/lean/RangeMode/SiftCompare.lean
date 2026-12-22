module

public import RangeMode.SiftCarry

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Acc

def record (v : Acc) : Mem := append 1 (fun _ => v.last) (Packed.Plan.record v.full)
def fetch (m : Mem) : Acc :=
  ⟨(List.range (m 1).toNat).map (fun i => (m (2+i)).toNat),(m 0).toNat⟩

theorem fetch_eq {v : Acc} {m : Mem} (hm : Agrees 4 m v.record)
    (h : v.full.length ≤ 2) : fetch m = v := by
  have hv : Agrees (1+2) (view m 1) (Packed.Plan.record v.full) :=
    right_part (n := 1) (m := 1+2) hm
  have h₀ : (m 0).toNat = v.last := by rw [hm 0 (by decide)]; rfl
  have h₁ : (m 1).toNat = v.full.length := Packed.Plan.rec_len hv
  have he : (List.range v.full.length).map (fun i => (m (2+i)).toNat) = v.full := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map,List.getElem_range]
    have := Packed.Plan.rec_elem hv h hi
    rwa [view,←Nat.add_assoc] at this
  rw [fetch,h₁,h₀,he]

end Acc

structure Pass where
  p : Format
  q : Format
  base : Nat
  hb : 0 < base
  grow : q.n = p.n+p.n
  room : p.a ≤ 2*q.a

namespace Pass

def replies (z : Pass) := z.base^z.p.a
def reply (z : Pass) (f : Vec) (g c : Nat) :=
  encode z.base z.p.a fun i => if i < z.p.len c then f (g*z.p.n + z.p.elem c i) % z.base else 0

theorem reply_small (z : Pass) (f : Vec) (g c : Nat) : z.reply f g c < z.replies := by
  apply encode_lt
  intro i _
  split
  · exact Nat.mod_lt _ z.hb
  · exact z.hb

theorem digit {z : Pass} {f : Vec} (hf : ∀ k, f k < z.base) {g c i : Nat}
    (hc : c < z.p.size) (hi : i < z.p.len c) :
    lane z.base (z.reply f g c) i = f (g*z.p.n + z.p.elem c i) := by
  let X := fun i => if i < z.p.len c then f (g*z.p.n + z.p.elem c i) % z.base else 0
  have hh : ∀ i < z.p.a, X i < z.base := by
    intro j _; dsimp [X]; split
    · exact Nat.mod_lt _ z.hb
    · exact z.hb
  rw [reply,read_lane hh (Nat.lt_of_lt_of_le hi (Format.len_le hc))]
  simp only [X,ite_eq_left hi,Nat.mod_eq_of_lt (hf _)]

def keep (z : Pass) (c A B : Nat) :=
  ((List.range (z.p.len c)).filter
    (fun i => decide (lane z.base A i = lane z.base B i))).map (z.p.elem c)

def check (x y : Vec) : Mask := fun k => decide (x k = y k)
def trim (z : Pass) (f : Mask) (g : Nat) (xs : List Nat) :=
  xs.filter (fun x => f (g*z.p.n+x))

theorem keep_eq {z : Pass} {x y : Vec} (hx : ∀ k, x k < z.base) (hy : ∀ k, y k < z.base)
    {c : Nat} (hc : c < z.p.size) (g : Nat) :
    z.keep c (z.reply x g c) (z.reply y g c) = z.trim (check x y) g (z.p.read c) := by
  rw [trim,Format.read,List.filter_map,keep]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [digit hx hc (List.mem_range.mp hi),digit hy hc (List.mem_range.mp hi)]
  rfl

def merged (z : Pass) (side b c A B : Nat) :=
  z.q.read b ++ lift (side*z.p.n) (z.keep c A B)
def transition (z : Pass) (side b c A B : Nat) :=
  Acc.fill z.q 2 (z.merged side b c A B)

theorem run_ok {z : Pass} {side b c A B : Nat} (hb : (z.q.read b).length < z.q.a)
    (hc : c < z.p.size) (h : Range z.q.n (z.merged side b c A B)) :
    let v := z.transition side b c A B
    v.OK z.q ∧ v.text z.q = z.merged side b c A B ∧ v.full.length ≤ 2 := by
  have hu : (z.keep c A B).length ≤ z.p.a := by
    rw [keep,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_range]; exact Format.len_le hc
  apply Acc.fill_ok h
  rw [merged,List.length_append,lift,List.length_map]
  have := z.room; omega

end Pass

end RangeMode.Sift
