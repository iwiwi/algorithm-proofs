module

public import Interval.RegisterStep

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

def ceiling (n : Nat) := 32*(4096*Width.span n)

variable {w : Params} {n δ : Nat} {s : State τ} {a : Action τ}

theorem capacity_room (w : Params) :
    4096*K*w.n ≤ ceiling w.n ∧
    Device.limit*w.n ≤ ceiling w.n ∧
    Counter.start w.n + 8*clock w.n + 32 ≤ ceiling w.n := by
  obtain ⟨_,_,_,_⟩ := Width.powers w.pos
  simp only [Device.limit,Engine.limit,ceiling,Counter.start,clock,Width.span,K]
  omega

def scale (w : Params) (tight : Narrow w) : Scale where
  n := w.n
  bits := w.w
  cap := ceiling w.n
  room := by
    have := (capacity_room w).1
    have := w.pos
    unfold K at *
    omega
  bitcount := by
    have := (capacity_room w).1
    have h : w.w+1 ≤ 2*w.n := narrow_line tight
    unfold K at *
    omega
  pow := by
    have := (capacity_room w).1
    unfold Narrow at tight
    unfold K at *
    omega
  budget := by
    have := (capacity_room w).1
    have := w.pos
    unfold K at *
    omega

theorem ceiling_bound (n : Nat) :
    ceiling n < 2^(97 + 4*(n.log2+1)) := Device.width_bound n

theorem tree_fields {t : Tree τ} {m : Nat} (fit : Phys.Tokens n t)
    (bal : t.balanced) (size : Phys.Sizes n t) (le : 2*n ≤ m) :
    TreeFit m t := by
  induction t with
  | empty => trivial
  | node k x l r il ir =>
    have token := fit x (by simp [Tree.elements])
    obtain ⟨small,left,right⟩ := size
    exact ⟨Nat.le_trans small le,bal.1,⟨by omega,by omega⟩,
      il (fun y mem => fit y (by simp [Tree.elements,mem])) bal.2.2.2.1 left,
      ir (fun y mem => fit y (by simp [Tree.elements,mem])) bal.2.2.2.2 right⟩

theorem slots_fields {z : Slots τ} {m : Nat} (fit : Phys.Entries n z)
    (le : n ≤ m) : Phys.Entries m z := by
  induction z with
  | nil => trivial
  | item v =>
    cases v with
    | none => trivial
    | some => exact Nat.lt_of_lt_of_le fit le
  | fork _ _ il ir => exact ⟨il fit.1,ir fit.2⟩

theorem state_fields (ok : Words w.n s) (bal : s.ctl.tree.balanced) (lo : 2 ≤ δ) :
    StateFit (ceiling w.n) δ s := by
  have large := (capacity_room w).1
  unfold K at large
  have := w.pos
  have h := ok.volume
  rw [Phys.outstanding,Phys.host] at h
  refine ⟨⟨tree_fields ok.tokens bal ok.sizes (by omega),
    ptr lo ?_ ok.stack.2 ok.stack.1 (by omega),
    ⟨by omega,slots_fields ok.entries (by omega)⟩⟩,?_,?_,?_,?_⟩
  · unfold boundFor; omega
  · have := ok.clock; omega
  · have := ok.base; omega
  · have := ok.delta; omega
  · have := ok.cached; omega

theorem jobs_fields {xs : Jobs τ} {m : Nat}
    (ok : ∀ i ∈ xs, i.key < n) (le : n ≤ m) : JobsFit (τ:=τ) m xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    exact ⟨Nat.le_trans (Nat.le_of_lt (ok i (List.mem_cons_self ..))) le,
      ih (fun j mem => ok j (List.mem_cons_of_mem i mem))⟩

theorem entry_fields (tight : Narrow w) (r : Ready w a) (lo : 2 ≤ δ) :
    fields (scale w tight) δ (entry w a) := by
  have param : Param (scale w tight) w := ⟨rfl,Nat.le_refl _⟩
  cases a with
  | start xs => exact ⟨⟨param,jobs_fields (τ:=τ) r.2.2 (scale w tight).keys⟩,trivial⟩
  | edit s e => exact ⟨⟨param,state_fields r.1 r.2.1 lo,r.2.2.1⟩,trivial⟩

end Registers
end Engine
end Interval.Live
