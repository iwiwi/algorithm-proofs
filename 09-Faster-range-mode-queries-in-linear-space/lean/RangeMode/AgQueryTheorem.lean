module

public import RangeMode.AgService

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Queries may depend on the entire history of returned words, most
recent first. The policy never appears in the machine's input. -/
abbrev Policy := List Nat → Nat × Nat

def Lawful (n : Nat) (policy : Policy) :=
  ∀ history, (policy history).1<(policy history).2 ∧ (policy history).2≤n

/-- Fresh argument registers at each invocation. Memory for the next
invocation is exactly the halted memory of this one. -/
def Dialogue (q : Program) (A : List Nat) (h budget : Nat) (policy : Policy) :
    Nat → List Nat → Tape → Prop
  | 0, _, _ => True
  | k+1, history, m =>
    let req := policy history
    let s := init [A.length,req.1,req.2,h] m
    let w := words 20 A.length
    ∃ t out, Valid w s ∧ Finishes q w s t out ∧ t≤budget ∧
      Within (h+budget) q w s t ∧ (∀ j≤t, EqTo h (run q w s j).mem m) ∧
      out.mem=m ∧ Exact A req.1 req.2 (out.reg 0) ∧
      Dialogue q A h budget policy k (out.reg 0::history) out.mem

variable {q : Program} {A : List Nat} {h budget : Nat} {m : Tape}

theorem ReadyIndex.play (hidx : ReadyIndex q A h m budget)
    (policy : Policy) (hl : Lawful A.length policy) (k : Nat) (history : List Nat) :
    Dialogue q A h budget policy k history m := by
  induction k generalizing history with
  | zero => trivial
  | succ k ih =>
    obtain ⟨hl,hz⟩ := hl history
    obtain ⟨t,out,hf,ht,hw,hp,hm,he⟩ := hidx.2 _ _ hl hz
    exact ⟨t,out,hidx.1.start hl hz,hf,ht,hw,hp,hm,he,hm.symm ▸ ih _⟩

/-- The all-size index and query theorem. Both constant factors and the
entire finite instruction list precede the input. No query or strategy
is known when the index is chosen. There is no constructor in this
statement. One header word is included in the retained size. -/
theorem index_queries :
    ∃ (q : Program) (c r : Nat), 0<c ∧ 0<r ∧
      ∀ A : List Nat, 0<A.length → (∀ x∈A, x<2^words 20 A.length) →
        let n := A.length
        let budget := c*parameter n
        budget^2*(n.log2+1)^4≤r*n*((n.log2+1).log2+1) ∧
        ∃ (h : Nat) (m : Tape),
          h+1≤16385*n ∧ h<2^words 20 n ∧ Small (words 20 n) m ∧
          (∀ i, h≤i → m i=0) ∧
          (∀ l z, l<z → z≤n → Serves q A h m budget l z) ∧
          ∀ policy, Lawful n policy → ∀ k, Dialogue q A h budget policy k [] m := by
  obtain ⟨q,c,hc,hq⟩ := service_all
  obtain ⟨D,hD⟩ := param_rate
  refine ⟨q,c,c^2*D+1,hc,Nat.succ_pos _,fun A hn hx => ?_⟩
  obtain ⟨h,m,hs⟩ := hq A ⟨hn,hx⟩
  exact ⟨rate_sub (Nat.le_refl _) (Nat.le_succ _) (rate_scale c (hD _ hn)),
    h,m,hs.1.limit,hs.1.header,hs.1.data,hs.1.pad,hs.2,
    fun policy hl k => hs.play policy hl k []⟩

end RangeMode.AG
