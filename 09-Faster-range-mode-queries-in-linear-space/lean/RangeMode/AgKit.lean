module

public import RangeMode.AgClipIndex

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Clip.Kit} {s n l : I → Nat}
  {a b v : I → Mem} {y : I → Tape} {L R F : I → Meet.Lists}

structure KitStats (e : Env I) (p : I → Clip.Kit) : Prop where
  stats : BundleStats e (fun i => (p i).toBundle)
  d : Know e (fun i => (p i).d)

theorem KitStats.pull (h : KitStats e p) (hf : Refines e g f) :
    KitStats g (fun i => p (f i)) := ⟨h.stats.pull hf,h.d.pull hf⟩

theorem KitStats.idx (h : KitStats e p) :
    ClipIndex e (fun i => (p i).z) := ⟨h.stats.stats,h.d⟩

theorem KitStats.big (h : KitStats e p) :
    Addr e (fun i => (p i).big) := h.stats.groups.addr.mul h.idx.store h.stats.stats.room

theorem KitStats.small (h : KitStats e p) :
    Addr e (fun i => (p i).smallCap) := by
  have he := h.stats.stats.room
  have hb : Addr e (fun i => (p i).B) :=
    (h.stats.groups.capProduct h.stats.stats.t he).congr (fun i => (p i).count)
  exact (Addr.literal he 33).mul (((he.two.capProduct h.d he).exp he).mul hb he) he

theorem KitStats.run (h : KitStats (e.showing l) p)
    (ha : Reader (e.showing l) a) (hb : Reader (e.showing l) b)
    (hv : Reader (e.showing l) v) (hs : Know (e.showing l) s)
    (hy : Instant (e.showing l) y) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).run (a i) (b i) (v i) (s i) (y i)).time ≤ n i)
    (hx : ∀ i, (p i).Tests (L i) (R i) (F i))
    (hz : ∀ i, (p i).Data (L i) (R i) (F i) (s i) (a i) (b i) (v i)) :
    Eval e (fun i => ((p i).run (a i) (b i) (v i) (s i) (y i)).val)
      (fun i => (p i).B + ((p i).run (a i) (b i) (v i) (s i) (y i)).time) := by
  apply Eval.mono (hd.race (w:=fun i => (p i).unitQuery (a i) (b i) (v i) (s i) (y i))
    (t:=fun i => (p i).t) h.stats.groups (fun i => (p i).gp) hy ht ?_)
  · intro i; rw [(p i).count]; exact Nat.le_refl _
  intro J g f j hf hj hi hw
  have hm := hd.short hf
  have he := h.pull hm
  have hk := hj.addr.mul he.idx.store he.stats.stats.room
  have hh (i) : Agrees ((p i).smallSize (F i) (s i)) (v i) ((p i).tape (F i) (s i)) :=
    fun _ h => (hz i).last _ (Nat.lt_of_lt_of_le h (Clip.Kit.tiny (hx i).third _))
  exact he.idx.run ((ha.pull hm).move hk) ((hb.pull hm).move hk)
    ((hv.pull hm).atIndex he.stats.groups hj) (hs.pull hm)
    (hy.pull hm) (hd.pull hf) (fun _ => hl _) hw
    (fun i => pack_at (hz _).left (hi i)) (fun i => pack_at (hz _).right (hi i))
    (fun i => index_ok (hh _) (hi i)) (fun i => (hx _).left.1 _ (hi i))
    (fun i => (hx _).right.1 _ (hi i)) (fun i => (hx _).third.1 _ (hi i))
    (fun _ => (hz _).seed)

end RangeMode.AG
