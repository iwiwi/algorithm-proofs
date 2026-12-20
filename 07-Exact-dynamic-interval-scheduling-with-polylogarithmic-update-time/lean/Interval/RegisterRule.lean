module

public import Interval.RegisterFormats

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {a c : Port}

structure Open (σ : Scale) (δ : Nat) (q : Req τ a) : Prop where
  low : 2 ≤ δ+1
  args : request σ (δ+1) q
  words : (Counter.request q).sum + 2 ≤ σ.cap
  bits : (Counter.request q).shift ≤ σ.bits
  space : q.buffers + 2 ≤ σ.cap
  banks : ∃ b, BanksFit σ b ∧ Storage.reqOK b q

structure Return (σ : Scale) (δ : Nat) (k : Frame τ a c) (v : Payload τ a) : Prop where
  low : 2 ≤ δ+1
  args : frame σ (δ+1) k
  reply : result σ (δ+1) a v
  prevArgs : frame σ δ k
  prevValue : result σ δ a v
  words : (Counter.result a v).sum + (Counter.frame k).sum + 2 ≤ σ.cap
  bits : (Counter.result a v).shift + (Counter.frame k).shift ≤ σ.bits
  space : resultCells a v + k.buffers + 2 ≤ σ.cap
  banks : ∃ b, BanksFit σ b ∧ Storage.frameOK b k ∧ Storage.valueOK b a v

def Start (σ : Scale) (δ : Nat) (q : Req τ a) :=
  Open σ δ q → command σ (δ+1) (dispatch q)

def Finish (σ : Scale) (δ : Nat) (k : Frame τ a c) (v : Payload τ a) :=
  Return σ δ k v → command σ (δ+1) (resume k v)

theorem same {σ : Scale} (x : Nat) (eq : x ≤ σ.cap) : x ≤ 2*σ.cap := by omega

theorem wide (σ : Scale) : σ.cap ≤ 2*σ.cap := by omega

theorem lit (σ : Scale) : 1 ≤ σ.cap := by have := σ.lit; omega

theorem param_update {σ : Scale} {w : Params} {d : Nat}
    (p : Param σ w) (le : d ≤ σ.bits) : Param σ (parameters w d) := by
  unfold parameters
  split
  · exact ⟨p.1,le⟩
  · exact p

theorem ArrayFit.length {σ : Scale} {h : Heap τ} (ok : ArrayFit σ h) :
    h.length ≤ σ.cap := Nat.le_trans (Nat.le_succ _) ok.enough

end Registers
end Engine
end Interval.Live
