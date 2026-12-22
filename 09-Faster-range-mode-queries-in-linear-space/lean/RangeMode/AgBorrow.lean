module

public import RangeMode.AgCheckMode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I : Type} {e : Env I} {l h d z n x t s : I → Nat} {v : I → Mem}

theorem Zone.erase (p : Zone e l h d z) (hz : ∀ i, e.m i (h i)=0)
    (hn : ∀ i, 2*n i≤z i) (hk : Know (e.showing l) n) (v : I → Mem) :
    Act (e.replace (output e h d n v)) e.m (fun i => 2*n i) := by
  let u := output e h d n v
  let a := fill e d (fun i => 2*n i) (fun i => coded (v i))
  have he : Act (e.replace u) a (fun _ => 0) := by
    have hf := e.keep p.visible p.room.mem (p.protect n v)
    refine (Act.write (p.room.replace u) (x:=h) (p.header.pull hf)
      (Know.zero _) p.low p.limit).congr ?_
    intro i j _
    change put (put _ (h i) (n i)) (h i) 0 j=paint _ _ _ _ _
    unfold put; split
    · subst j
      exact ((paint_prefix (Nat.le_refl (d i)) (h i) (p.before i)).trans (hz i)).symm
    rfl
  have hr := p.region (p.prefix.two.mul hk (p.sized (fun i => Nat.le_trans (hn i)
    (Nat.le_add_left ..)))) hn
  have hh := hr.clear (fun i => coded (v i)) (fun i j hj =>
    p.blank i j (Nat.lt_of_lt_of_le hj (hn i)))
  exact (he.seq hh).mono (fun i => Nat.le_of_eq (Nat.zero_add _))

/-- A finite instruction computation with a temporary signed table and
a temporary length word. Both are returned zeroed. -/
theorem Zone.useEval (p : Zone e l h d (fun i => 2*n i+s i))
    (hz : ∀ i, e.m i (h i)=0) (hk : Know (e.showing l) n)
    (ht : ∀ i, 2*n i≤t i) (hw : Writes (e.showing l) n v t s)
    (use : ∀ {J : Type} {g : Env J} {f : J → I},
      Refines (e.showing l) g f → Cached g (fun i => n (f i)) (fun i => v (f i)) →
      Eval g (fun i => x (f i)) (fun i => t (f i))) :
    Eval e x t := by
  have ha (i : I) : 2*n i≤2*n i+s i := Nat.le_add_right ..
  refine (hw (Refines.refl _) p).scratch ?_ ((p.erase hz ha hk v).mono ht)
  have hh := use (p.cachedRefines ha v) (p.cached ha v)
  exact hh.pull ((e.replace _).showing_refines _ (fun i =>
    Nat.le_of_lt ((p.shrink ha).fit i)) p.room.mem)

end RangeMode.AG
