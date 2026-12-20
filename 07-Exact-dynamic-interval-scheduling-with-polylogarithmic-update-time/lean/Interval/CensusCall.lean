module

public import Interval.CensusBanks

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Storage (after entry Banks)
open Online (Request Reply)
open Format (Shell update stepAction)

variable {w : Params} {a : Engine.Action τ} {tight : Narrow w}
   {q : Reply τ} {es : List (Request τ)} {c : Shell}
   {v : Done τ} {b : Banks τ} {t h d : Nat}

/-- Space needed at a point of the same two histories. The
inequality includes the transient reservations of the next instruction.
At halt even the unused reserves fit inside the reported peak. -/
structure Present (w : Params) (a : Engine.Action τ) (q : Reply τ) (c : Shell)
    (i : Nat) (s : Banks τ) (ts : List (Tree τ)) : Prop where
  arrays : Storage.valid s (after (entry w a) i)
  records : Served (after (entry w a) i) s ts
  overlap : let y := after (entry w a) i
            4096*(c.space + s.count + 5 + ts.length + (pool (atStep y).roles).length +
              Host.fresh y + (heads y + Format.buffers (encoding y)) +
              Scratch.reserve y + a.input + 16) ≤ q.peak

theorem present (link : Format.Report w a q c) (l : Device.Ledger w a v b t h d)
    {bs : Nat → Banks τ} {hs : Nat → List (Tree τ)}
    (bank : Series (Storage.prior a) (entry w a) b t bs)
    (host : Trail (entry w a) a.prior hs) {i : Nat} (le : i ≤ t) :
    Present w a q c i (bs i) (hs i) := by
  have ok := bank.coherent _ le
  obtain ⟨sound,_,live,bound⟩ := host.backed i
  refine ⟨ok,serve sound live ok (Format.secure w a i),?_⟩
  dsimp only
  rw [footprint,link.peak,l.peak]
  have size := (bank.size le).2
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · rw [l.path.endAt] at bound ⊢
    have fresh : Host.fresh (.halt v : Config τ .finished) = 0 := rfl
    have res : Scratch.reserve (.halt v : Config τ .finished) = 4 := rfl
    rw [fresh,res,(Scratch.end_size v).1]
    omega
  · have tmp := overlap l.path lt
    have made := Host.made_mono (entry w a) (show i+1 ≤ t from lt)
    rw [Host.made] at made
    omega

/-- One witness for all times, from entry through the halted result. -/
def Call (w : Params) (tight : Narrow w) (a : Engine.Action τ) (q : Reply τ)
    (c : Shell) : Prop :=
  ∃ v b t h d bs hs, Device.Ledger w a v b t h d ∧ q.server.core = v.state ∧
    q.answer = v.state.cached ∧ Layout.Pools w a v b t ∧
    Series (Storage.prior a) (entry w a) b t bs ∧ Trail (entry w a) a.prior hs ∧
    (∀ i, i ≤ t → Registers.At w a tight i ∧ Present w a q c i (bs i) (hs i))

theorem call (r : Format.Report w a q c ∧ Format.physical w tight a q c) :
    Call w tight a q c := by
  obtain ⟨link,v,b,t,h,d,l,u,j,p,num,_⟩ := r
  obtain ⟨bs,bank⟩ := chain l.path
  obtain ⟨hs,host⟩ := trail w a
  exact ⟨v,b,t,h,d,bs,hs,l,u,j,p,bank,host,fun i le =>
    ⟨num i le,present link l bank host le⟩⟩

def History (w : Params) (tight : Narrow w) (a : Engine.Action τ) (q : Reply τ)
    (c : Shell) : List (Request τ) → Prop
  | [] => Call w tight a q c
  | e::es => Call w tight a q c ∧ History w tight (stepAction q e)
      (Online.edit w q.server e) (update q.server.pool e) es

theorem history (r : Format.Trace w tight a q c es) : History w tight a q c es := by
  induction es generalizing a q c with
  | nil => exact call r
  | cons _ _ ih => exact ⟨call r.1,ih r.2⟩

end Census
end Engine
end Interval.Live
