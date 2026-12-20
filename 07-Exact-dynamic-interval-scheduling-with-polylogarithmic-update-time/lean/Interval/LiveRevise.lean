module

public import Interval.LiveRecombine

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree)
variable {τ : Domain}

variable {X : Times τ} {w : Params} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {m h c : Nat} {p q : Pool τ.T} {f : Fresh} {G L R : List Nat} {i : Job τ.T}
  {s : Spine τ} {u : Book τ}


theorem lone_price {k c b : Nat} (hk : 1 ≤ k) (hc : c = 0) (hb : 1 ≤ b) :
    1 + k*c ≤ k*b := by
  rw [hc,Nat.mul_zero,Nat.add_zero]
  exact Nat.le_trans hk (Nat.le_mul_of_pos_right _ hb)

theorem revise_leaf (zone : Region X z .empty p) (e : Excise p i q)
    (old : Layer X z .empty p f u G c) :
    Changed.Valid X w z .empty p q f i G c h (revise w z i .empty u s) := by
  have known := zone.seen i (excise_mem e)
  have nil : q = [] := by
    have single := zone.single (excise_mem e)
    obtain ⟨a,b,rfl,rfl⟩ := e
    have := congrArg List.length single
    simp at this
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_append]
    omega
  subst q
  have above := newAbove zone e old
  have loss : c = 0 := old.2.trans (lost_zero e (zone.remove e).sorted (Compact.gap (zone.remove e)).1)
  have all := Local.inherit (p:=[]) (f:=f) (t:=.empty) rfl
    (Index.empty X z .empty) above
  refine ⟨_,⟨all,rfl⟩,known.real,known.coords.2.symm,?_,.idle (Nat.le_refl _)⟩
  have pos : 1 ≤ fee h + phi X z [] ((num X i).r::G) := by unfold fee; omega
  exact lone_price (block_pos w) loss pos

theorem revise_ok (world : World w X) (zone : Region X z t p) (e : Excise p i q)
    (old : Layer X z t p f u G c) (idx : Index X z t (older X f q) s)
    (short : t.height ≤ h) (top : h ≤ Direct.height w.w) :
    Changed.Valid X w z t p q f i G c h (revise w z i t u s) := by
  induction t generalizing h z p q G u c s with
  | empty => exact revise_leaf zone e old
  | node m x l r il ir =>
    rw [Tree.height] at short
    cases h with
    | zero => omega
    | succ h =>
      have zn := zone.remove e
      have a := idx.left
      have b := idx.right
      rw [older_lower] at a
      rw [older_upper] at b
      have oo := old
      obtain ⟨_, L, R, cl, cr, le, re, sub, eq⟩ := oo
      rw [revise]
      split
      next test =>
        obtain ⟨cut, same⟩ := excise_left e test
        obtain ⟨ca, valid, real, term, bill, heap⟩ := il (h := h) zone.left cut le a (by omega) (by omega)
        rw [same] at re
        have endLe := zone.ends x (num X i)
          (List.mem_map.mpr ⟨i,excise_mem cut,rfl⟩)
        have cap := scan_last_le (zn.ends x) endLe
        have see := (re.here.ready zn.right).read real.low.ok
          (by rw [term]; exact cap)
        refine recombine_ok world zone e old idx valid re (sub.add_left _) (see.asReal real)
          ?_ (by omega) (by omega)
          ((re.here.fast world zone.axis.right.point (by omega)).point _) ?_ ?_
          (.idle (cost:=0) (Nat.zero_le _)) (Nat.le_refl _)
        · rw [see.last,term]
          exact (congrArg Out.last (scan_append (image X (lower x q))
            (image X (upper x q)) (num X i).r) |>.symm).trans
              (congrArg (fun xs => (scan xs (num X i).r).last)
                (mapped_parts X x zn.order))
        · simp only [eq,Nat.mul_add] at bill ⊢; omega
        · exact heap
      next test =>
        obtain ⟨same, cut⟩ := excise_right e test
        obtain ⟨ca, valid, real, term, bill, heap⟩ := ir (h := h) zone.right cut re b (by omega) (by omega)
        rw [same] at le
        refine recombine_ok world zone e old idx le valid (sub.add_right _) real
          ?_ (by omega) (by omega) (Nat.zero_le _) ?_
          (.idle (cost:=0) (Nat.zero_le _)) heap (by omega)
        · have endGe := zone.right.starts (num X i)
            (List.mem_map.mpr ⟨i,excise_mem cut,rfl⟩)
          have cap : Ends (num X i).r (image X (lower x q)) := fun j hj =>
            Nat.le_trans (zn.ends x _ hj) endGe
          have skip := scan_ghost (j := num X i) (image X (upper x q)) cap
          rw [mapped_parts X x zn.order] at skip
          exact term.trans skip.symm
        · simp only [eq,Nat.mul_add] at bill ⊢; omega

end Interval.Live
