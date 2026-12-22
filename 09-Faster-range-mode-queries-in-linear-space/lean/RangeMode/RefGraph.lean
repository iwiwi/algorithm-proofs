module

public import RangeMode.RefGreedy

@[expose] public section

namespace RangeMode.Ref
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Graph

def choice (p : Graph) (s g k : Nat) :=
  Directory.champion (fun i => bit (p.edge g (p.ref i) k)) s

theorem assignment {p : Graph} {s g k : Nat} (h : p.free s g k = false) :
    p.choice s g k < s ∧ p.edge g (p.ref (p.choice s g k)) k = true := by
  have hx : ∃ i < s, p.edge g (p.ref i) k = true := by
    apply Classical.byContradiction; intro hn
    have hf := (p.free_iff s g k).mpr fun i hi =>
      Bool.eq_false_iff.mpr (fun he => hn ⟨i,hi,he⟩)
    rw [hf] at h; contradiction
  obtain ⟨i,hi,he⟩ := hx
  obtain ⟨ht,hu⟩ := Directory.champion_spec (Nat.zero_lt_of_lt hi)
    (fun u => bit (p.edge g (p.ref u) k))
  have hv : bit (p.edge g (p.ref i) k) ≤ bit (p.edge g (p.ref (p.choice s g k)) k) := hu i hi
  rw [he] at hv
  refine ⟨ht,?_⟩
  cases e : p.edge g (p.ref (p.choice s g k)) k
  · rw [e] at hv; exact False.elim (Nat.not_succ_le_zero 0 hv)
  · rfl

end Graph

structure Core where
  b : Frame
  dp : 0 < b.p.D
  gp : 0 < b.p.G

namespace Core

def cut (a : Core) (P : Prefixes) (g h z : Nat) := a.b.center P g h - z

def edge (a : Core) (P : Prefixes) (g h k : Nat) :=
  (List.range 4).any fun z => a.b.quotient P g k + a.cut P g h z == a.b.quotient P h k

def graph (a : Core) (P : Prefixes) : Graph := ⟨a.b.p.G,a.b.p.D,a.gp,a.edge P⟩

theorem edge_iff (a : Core) (P : Prefixes) (g h k : Nat) :
    (a.graph P).edge g h k = true ↔
    ∃ z < 4, a.b.quotient P g k + a.cut P g h z = a.b.quotient P h k := by
  simp [graph,edge]

theorem top_edge {a : Core} {P : Prefixes} {i j k : Nat}
    (h : a.b.Monotone P) (hk : k < a.b.p.D) (hij : i ≤ j)
    (hv : a.b.good P i j k) (ht : ∀ r < a.b.p.D, score P i j r ≤ score P i j k) :
    (a.graph P).edge (a.b.anchor i) (a.b.anchor j) k := by
  let c := a.b.center P (a.b.anchor i) (a.b.anchor j)
  let u := a.b.coarsePair P i j k
  have hc : u ≤ c := (Directory.champion_spec a.dp (a.b.coarse P
    (a.b.anchor i) (a.b.anchor j))).2 k hk
  have hl : ¬ u+4 ≤ c := by
    intro hh
    obtain ⟨r,hr,he⟩ := Frame.far_loses h hk hij hv hh
    exact Nat.not_le_of_gt he (ht r hr)
  apply (a.edge_iff ..).mpr
  refine ⟨c-u,by omega,?_⟩
  change _ + (c-(c-u)) = _
  rw [show c-(c-u) = u by omega]
  exact Frame.coarse_good h hk hij hv

def free (a : Core) (P : Prefixes) := (a.graph P).free a.b.Z
def choice (a : Core) (P : Prefixes) := (a.graph P).choice a.b.Z
def ref (a : Core) (P : Prefixes) := (a.graph P).ref

def shift (a : Core) (P : Prefixes) (g k : Nat) :=
  let h := a.ref P (a.choice P g k)
  a.b.center P g h - (a.b.quotient P h k-a.b.quotient P g k)

theorem assigned {a : Core} {P : Prefixes} {g k : Nat} (h : a.free P g k = false) :
    let i := a.choice P g k
    let b := a.ref P i
    i < a.b.Z ∧ a.shift P g k < 4 ∧
      a.b.quotient P g k + a.cut P g b (a.shift P g k) = a.b.quotient P b k := by
  obtain ⟨hi,he⟩ := Graph.assignment h
  obtain ⟨z,hz,hx⟩ := (a.edge_iff ..).mp he
  refine ⟨hi,?_⟩
  dsimp only [shift,ref,choice,cut] at hx ⊢
  omega

end Core

end RangeMode.Ref
