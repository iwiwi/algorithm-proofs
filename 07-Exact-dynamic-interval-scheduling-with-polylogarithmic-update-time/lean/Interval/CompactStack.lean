module

public import Interval.CompactTree

@[expose] public section

namespace Interval.Compact
open Direct Retention
open OrderedKeys (Tree)
variable {τ : Domain}

def price (X : Times τ) (t : Tree τ) : Direct.Frames τ → Nat
  | [] => 0
  | b::bs => treePrice X none t b.patch (Direct.current bs) + price X t bs

theorem expand_limit {n a b c : Nat} {x : Weights} (h : Pass n a x c) (le : a ≤ b) :
    Pass n b x c := by
  cases h with
  | empty => exact .empty _
  | more h s l k r u => exact .more h s l (Nat.le_trans k le) r u

variable {X : Times τ} {t : Tree τ} {s : Direct.Frames τ} {p : Pool τ.T}
  {c d n j r a blocks : Nat} {x : Weights}

theorem chain_price
    (pos : 0 < n) (size : t.size ≤ 2*n) (bal : t.balanced)
    (young : j ≤ n) (fits : n ≤ 2^d) (jobs : p.length ≤ n)
    (stack : Direct.Chain X t a s p c) (layout : Direct.Layout d r s)
    (age : a ≤ j) (rank : a ≤ 2^r) (total : a + Direct.weight s = 2^(d+1) + j)
    (done : Pass (4*n) (min (4*a) (2*2^r)) x blocks) :
    BoundedPass (4*n) (price X t s + blocks) := by
  have vol : volume t.size ≤ 2*(4*n) := by unfold volume; omega
  induction s generalizing a p c r x blocks with
  | nil =>
    rw [Direct.weight,Nat.pow_succ] at total
    omega
  | cons b bs ih =>
    obtain ⟨reg,f,A,lc,cc,prev,lay,anchors,_⟩ := stack
    obtain ⟨lr,hr,live,rest⟩ := layout
    have width := Nat.le_trans rank (Nat.pow_le_pow_right (n := 2) (by decide) lr)
    have sub := split_length X f p
    have lim : (localJobs X f p).length ≤ 2^b.rank := by
      rw [Direct.Frame.items,lay.here.payload.items (ord_jobs reg.order X f)] at live
      exact live
    obtain ⟨w,root⟩ := geometry reg bal lay prev.index (Nat.le_refl _) (Nat.le_refl _)
    rw [Direct.weight] at total
    rw [price]
    by_cases endp : bs = []
    · subst bs
      have grown := expand_limit done (b := 4*n) (by omega)
      rw [price,Nat.add_zero]
      exact ⟨_,_,_,_,_,_,_,_,root,vol,by omega,grown,rfl⟩
    · have below : b.rank+1 ≤ d+1 := by
        cases bs with
        | nil => contradiction
        | cons h tail => exact Nat.le_trans rest.1 rest.2.1
      have prevage : a + 2^b.rank ≤ 2^(b.rank+1) := by rw [Nat.pow_succ]; omega
      have nextAge : a + 2^b.rank ≤ j := by
        rcases rest.lag_sum below prevage with smaller | big
        · rw [Nat.pow_succ 2 b.rank] at smaller
          have := Nat.pow_pos (a := 2) (by decide) (n := b.rank)
          omega
        · have nonempty : 0 < bs.length := List.length_pos_iff.mpr endp
          omega
      have paid := Pass.more (s := 4*2^b.rank)
        (limit := min (4*(a+2^b.rank)) (2*2^(b.rank+1)))
        root vol (by omega) (by rw [Nat.pow_succ]; omega) (by have := Nat.pow_le_pow_right (n := 2) (by decide) lr; omega) done
      have q := ih (by omega) prev rest nextAge prevage (by omega) paid
      rw [Nat.add_assoc,Nat.add_left_comm (treePrice ..)]
      exact q

variable {w : Params} {u : Core τ} {age money : Nat}

theorem collection (h : Direct.Active w X age u p money) (time : age ≤ w.n) :
    BoundedPass (4*w.n) (price X u.tree u.frames) := by
  obtain ⟨q,c,chain,perm,_⟩ := h.ledger
  have len := h.valid.2.1
  rw [← perm.length_eq] at len
  have big := h.size
  have e := chain_price w.pos (by omega : u.tree.size ≤ 2*w.n)
    h.balanced time w.fits len chain h.layout (Nat.zero_le _) (Nat.zero_le _)
    (by rw [Nat.zero_add,h.room]) (.empty _)
  rwa [Nat.add_zero] at e

theorem active_price (h : Direct.Active w X age u p money) (time : age ≤ w.n) :
    price X u.tree u.frames ≤ 2013265920*w.n := by
  have := (collection h time).bound
  unfold Retention.factor at this
  omega

end Interval.Compact
