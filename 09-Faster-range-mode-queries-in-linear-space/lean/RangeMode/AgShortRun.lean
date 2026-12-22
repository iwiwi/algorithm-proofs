module

public import RangeMode.AgCutoff

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Concrete

def shortBuild (n : Nat) := 1345*(n*2^Linear.grid (n.log2+1))*Concrete.build.cost
def shortQuery (n : Nat) := 24000*2^(n.log2+1-Linear.grid (n.log2+1))*Concrete.query.cost

set_option maxRecDepth 4096 in
theorem shortPure : (Concrete.query.code 0).all isPure := by decide

def shortPre (n : Nat) : Arena := ⟨width n,0,cap n⟩
def shortArena (n : Nat) : Arena := ⟨width n,32*n,cap n⟩

structure ShortIndex (A : List Nat) (p : State) : Prop where
  valid : Valid (width A.length) p
  length : p.reg 0=32*A.length
  idx : Concrete.Index A (Linear.grid (A.length.log2+1)) (A.length.log2+1-
    Linear.grid (A.length.log2+1)) (A.length.log2+1) p.mem

def initBuild := Block.command Concrete.build
def initAsk := Block.command Concrete.query

variable {A : List Nat} {p : State} {l z K : Nat}

theorem valid_pre (hn : 0<A.length) (hx : ∀ x∈A, x<2^width A.length) :
    Valid (width A.length) (startPre A) := by
  apply init_valid _ (raw_small hx)
  intro i hi
  have := cap_fits hn
  simp at hi; unfold cap at this; omega

theorem init_run (hn : 0<A.length) (hx : ∀ x∈A, x<2^width A.length) :
    ∃ u v, Goes (shortPre A.length) initBuild (input [A.length]) (Positions.key A) u v
      (shortBuild A.length) ∧ ∀ pc, ShortIndex A ⟨pc,u,v⟩ := by
  have hv := valid_pre hn hx
  obtain ⟨u,v,hu,hi,he⟩ := Concrete.construct (Linear.choose_scale hn) rfl rfl hx
  obtain ⟨w,hw,hs⟩ := viaExec (a:=shortPre A.length) (x:=input [A.length]) he
    (Nat.le_of_lt (cap_fits hn)) (Nat.le_refl _) (Or.inl rfl)
    (Same.init [A.length] _ (by simp)) hv
  exact ⟨w,v,hw,fun _ => ⟨hw.valid hv,(hs.1 0).trans hu,hi⟩⟩

theorem ShortIndex.start (h : ShortIndex A p) (hl : l<z) (hz : z≤A.length) :
    Valid (width A.length) (startQuery p A.length l z) := by
  apply init_valid
  · intro x hx
    have := cap_fits (show 0<A.length by omega)
    have := h.valid.1 0
    simp at hx
    unfold cap at *
    omega
  intro i
  unfold retained; split
  · exact h.valid.2 _
  exact Nat.pow_pos (by decide)

theorem ShortIndex.go (h : ShortIndex A p) (hl : l<z) (hz : z≤A.length) :
    let s := startQuery p A.length l z
    ∃ u, Goes (shortArena A.length) initAsk s.reg s.mem u s.mem (shortQuery A.length) ∧
      Exact A l z (u 0) := by
  intro s
  have hn : 0<A.length := by omega
  have hh := Linear.choose_scale hn
  have hk : Keep (32*A.length) p.mem s.mem := fun i hi => by
    change retained p (p.reg 0) i = _
    rw [retained,h.length,ite_eq_left hi]
  obtain ⟨w,he,hw⟩ := query_exec hh rfl rfl (index_stays hh h.idx hk) hl hz
  have hs : Same (input [A.length,l,z,32*A.length]) s.mem ⟨0,s.reg,s.mem⟩ := by
    rw [←h.length]; exact Same.init [_,_,_,_] _ (by simp)
  obtain ⟨u,hg,hu⟩ := viaExec (a:=shortArena A.length) (x:=s.reg) hw
    (Nat.le_of_lt (cap_fits hn)) (Nat.le_refl _) (Or.inr shortPure) hs (h.start hl hz)
  exact ⟨u,hg,by rw [show u 0=w 0 from hu.1 0]; exact he⟩

end RangeMode.AG
