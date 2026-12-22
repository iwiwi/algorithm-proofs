module

public import RangeMode.ClipPrice

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

/-- Group all sections into one query. A hash selection is shared
across sections. -/
structure Kit extends Meet.Bundle where
  d : Nat
  hd : d ≤ toBundle.r

namespace Kit

def z (p : Kit) : Index := ⟨p.toAtlas,p.d,p.hd⟩
def heavy (p : Kit) (l : Lists) :=
  (∀ i < p.groups, p.small (l i)) ∧ total p.groups (fun i => (l i).n) ≤ 72*(p.z.scale*(p.B*p.t))
def light (p : Kit) (f : Lists) :=
  (∀ i < p.groups, p.small (f i)) ∧ zeta p.d*total p.groups (fun i => (f i).n) ≤ p.B*p.t

def big (p : Kit) := p.groups*p.z.store
def tapeSize (p : Kit) (f : Lists) (s : Nat) (i : Nat) := p.z.short (f i) s
def smallSize (p : Kit) (f : Lists) (s : Nat) := storage p.groups (p.tapeSize f s)
def smallCap (p : Kit) := 33*(2^(2*p.d)*p.B)
def table (p : Kit) (l : Lists) := pack p.z.store fun i => p.z.fill (l i)
def tape (p : Kit) (f : Lists) (s : Nat) :=
  assemble p.groups (p.tapeSize f s) fun i => p.z.compact (f i) s

def unitQuery (p : Kit) (a b v : Mem) (s : Nat) (g : Vec) (i : Nat) :=
  p.z.run (view a (i*p.z.store)) (view b (i*p.z.store)) (atIndex p.groups v i) s g
def run (p : Kit) (a b v : Mem) (s : Nat) (g : Vec) :=
  race g (p.unitQuery a b v s g) p.groups

def bill (p : Kit) (l r f : Lists) (s : Nat) :=
  total p.groups (fun i => p.z.quote (l i) (r i) (f i) s)

theorem long (p : Kit) : p.big ≤ p.B*p.Z^27 :=
  Nat.mul_le_mul p.count_le p.z.store_le

theorem flen {p : Kit} {f : Lists} (h : p.light f) :
    total p.groups (fun i => (f i).n) ≤ p.B*p.t :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) h.2

theorem tiny {p : Kit} {f : Lists} (h : p.light f) (s : Nat) :
    p.smallSize f s ≤ p.smallCap := by
  have ht := total_le (n := p.groups) (fun i hi => Index.memory (z := p.z) (h.1 i hi) s)
  change total p.groups (fun i => p.tapeSize f s i*p.t) ≤
    total p.groups (fun i => 16*(2^(2*p.d)*(p.t*p.t+(f i).n))) at ht
  simp only [total_scale,total_add,total_const,p.count,Nat.mul_comm p.t p.B] at ht
  apply Nat.le_of_mul_le_mul_right _ p.tp
  have hx : total p.groups (p.tapeSize f s)*p.t ≤ 32*(2^(2*p.d)*(p.B*p.t)) := by
    rw [Nat.mul_comm,← total_scale]
    have hv : total p.groups (fun i => p.t*p.tapeSize f s i) =
        total p.groups (fun i => p.tapeSize f s i*p.t) := total_congr (fun _ _ => Nat.mul_comm ..)
    rw [hv]
    apply Nat.le_trans ht
    have he := Nat.mul_le_mul_left (2^(2*p.d)) (flen h)
    rw [Nat.mul_add]; omega
  have hh := Nat.le_trans (Nat.mul_le_mul_right p.t p.count_le)
    (Nat.le_mul_of_pos_left (p.B*p.t) (Nat.pow_pos (by decide : 0 < 2) (n := 2*p.d)))
  rw [smallSize,storage,Nat.add_mul,smallCap,Nat.mul_assoc,Nat.mul_assoc]; omega

end Kit

end RangeMode.Clip
