module

public import RangeMode.FamilyChain

@[expose] public section

namespace RangeMode.Family
open Probe Packed Thin Digits Deep

open Deep.Sim

theorem cert_ok {p : Sim} {C : Nat} {X X' : Book} {pick : Vec} {m : Mem}
    (hx : ∀ a < p.G, Bounded (pool p C).D p.l (X' a)) (h : Covers p C pick X X')
    (hm : Agrees (pool p C).certSize m ((pool p C).cert X')) {r s i j : Nat}
    (hr : r < p.A) (hs : s < 2^p.t) (hi : i < p.G) (hj : j < p.G) (c : Nat) :
    (pool p C).clean m (pick r) s i j c ↔
      TrueOn p.t s c (segment p.t r (X i)) (segment p.t r (X j)) := by
  rw [clean_iff hx hm (h.small _ hr) hs hi hj]
  dsimp only [TrueOn,segment,pool]
  exact forall_congr' fun a => forall_congr' fun ha => by
    rw [h.equal i hi r hr a ha,h.equal j hj r hr a ha]

def repair (p : Sim) (C : Nat) (pick : Vec) (certs : Mem) (i j c m : Nat) (S x y : Vec)
    (f : Stamp) : Nat → Work Vec
  | 0 => ⟨fun _ => 0,8⟩
  | r+1 =>
    let a := repair p C pick certs i j c m S x y f r
    if (pool p C).clean certs (pick r) (S r) i j c then Work.charge 128 a
    else ⟨scatter x y c m f p.t r a.val p.t,a.time+128+4096*p.t⟩

theorem repair_spec {p : Sim} {C : Nat} {X X' : Book} {pick : Vec} {i j c m n : Nat} {certs : Mem} {S : Vec}
    (hx : ∀ a < p.G, Bounded (pool p C).D p.l (X' a)) (h : Covers p C pick X X')
    (hm : Agrees (pool p C).certSize certs ((pool p C).cert X')) (hi : i < p.G) (hj : j < p.G)
    (hs : ∀ r < p.A, S r < 2^p.t) (hc : p.Modular (X i) (X j) S c m)
    (f : Stamp) (hn : n ≤ p.A) :
    let a := repair p C pick certs i j c m S (X i) (X j) f n
    (∀ v, a.val v = debits (X i) (X j) c m f (n*p.t) v) ∧
    a.time ≤ 8+128*n+4096*p.t*load (n*p.t) c (X i) (X j) m := by
  induction n with
  | zero => simp [repair,debits,load,total]
  | succ r ih =>
    obtain ⟨hv,ht⟩ := ih (by omega)
    have hr : r < p.A := by omega
    have hh := (cert_ok hx h hm hr (hs r hr) hi hj c).trans (clear_iff hc hr)
    have hl : load ((r+1)*p.t) c (X i) (X j) m =
        load (r*p.t) c (X i) (X j) m + spent (X i) (X j) c m p.t r := by
      unfold load; rw [Nat.succ_mul,Mix.total_plus]; rfl
    have hd (v : Nat) : debits (X i) (X j) c m f ((r+1)*p.t) v =
        debits (X i) (X j) c m f (r*p.t) v +
        total p.t (fun u => expense (X i) (X j) c m f (pair p.t r u) v) := by
      unfold debits; rw [Nat.succ_mul,Mix.total_plus]; rfl
    rw [repair]
    dsimp only
    rw [hl,Nat.mul_add (4096*p.t)]
    split
    · rename_i he
      have hz := hh.mp he
      refine ⟨fun v => ?_,by dsimp only [Work.charge]; omega⟩
      have hh' : total p.t (fun u => expense (X i) (X j) c m f (pair p.t r u) v) ≤
          spent (X i) (X j) c m p.t r := by
        apply count_le; exact fun _ _ h => (Bool.and_eq_true_iff.mp h).1
      dsimp only [Work.charge]; rw [hv,hd]; omega
    · rename_i he
      have hp := Nat.pos_of_ne_zero (fun e => he (hh.mpr e))
      have := Nat.le_mul_of_pos_right (4096*p.t) hp
      exact ⟨fun v => by dsimp only; rw [scatter_spec,hv,hd],by dsimp only; omega⟩

end RangeMode.Family
