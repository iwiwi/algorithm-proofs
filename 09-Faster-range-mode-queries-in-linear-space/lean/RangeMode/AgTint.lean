module

public import RangeMode.AgTintSwitch

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder
variable {I : Type} {e : Env I} {p : I → Clip.Kit}
  {a b v : I → Mem} {s y : I → Tape} {n l : I → Nat} {x : I → Tint.Job}

theorem KitStats.tint (h : KitStats (e.showing l) p)
    (ha : Reader (e.showing l) a) (hb : Reader (e.showing l) b)
    (hv : Reader (e.showing l) v) (hs : Instant (e.showing l) s)
    (hy : Instant (e.showing l) y) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (hn : ∀ i, 5300000000*(p i).B≤n i)
    (hx : ∀ i, (x i).good (p i)) (hw : ∀ i, Tint.Works (x i) (p i) (s i))
    (hz : ∀ i, Tint.Data (x i) (p i) (s i) (a i) (b i) (v i)) :
    Eval e (fun i => (Tint.query (p i) (a i) (b i) (v i) (s i) (y i)).val)
      (fun i => (p i).B) := by
  have ht i := (Tint.query_ok (hx i) (hw i) (hz i) (y i)).1
  refine Eval.atTime (hd.race (w:=fun i => Tint.single (p i) (a i) (b i) (v i) (s i) (y i))
    (t:=fun i => (p i).t) h.stats.groups (fun i => (p i).gp) hy
    (fun i => Nat.le_trans (ht i) (hn i)) ?_) 5300000001 ?_
  case refine_2 =>
    intro i
    rw [(p i).count]
    have hh := ht i
    unfold Tint.query at hh; omega
  intro J g f j hf hj hi hh
  have hm := hd.short hf
  have he := h.pull hm
  have hk := hj.addr.mul he.idx.store he.stats.stats.room
  have hp i := Clip.Kit.tests (hx i).1 (hx i).2.1 (hx i).2.2.1 (x i).X (x i).Y
  have ht' (i) : Agrees (Tint.used (p i) ((x i).f (p i)) (s i)) (v i)
      (Tint.tape (p i) ((x i).f (p i)) (s i)) :=
    fun _ h => (hz i).last _ (Nat.lt_of_lt_of_le h (Tint.tiny (hp i).third _))
  exact he.idx.run ((ha.pull hm).move hk) ((hb.pull hm).move hk)
    ((hv.pull hm).atIndex he.stats.groups hj) (hs.get hm hj)
    (hy.pull hm) (hd.pull hf) (fun _ => hl _) hh
    (fun i => by
      have hh' := (hz (f i)).left
      unfold Clip.Kit.first Clip.Kit.table Clip.Kit.big at hh'
      exact pack_at hh' (hi i)) (fun i => by
      have hh' := (hz (f i)).right
      unfold Clip.Kit.first Clip.Kit.table Clip.Kit.big at hh'
      exact pack_at hh' (hi i))
    (fun i => index_ok (ht' _) (hi i)) (fun i => (hp _).left.1 _ (hi i))
    (fun i => (hp _).right.1 _ (hi i)) (fun i => (hp _).third.1 _ (hi i))
    (fun i => (hw _).1 _ (hi i))

end RangeMode.AG
