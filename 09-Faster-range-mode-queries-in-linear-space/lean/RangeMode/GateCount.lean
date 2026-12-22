module

public import RangeMode.GateLift
public import RangeMode.PackedContest

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

namespace Plan

def slots (p : Plan) := p.b.Z*(p.b.Z*(p.b.num*p.H.body))

def store (p : Plan) (a : Menus) (P : Prefixes) :=
  pack (p.b.Z*(p.b.num*p.H.body)) fun m =>
    pack (p.b.num*p.H.body) fun s =>
      pack p.H.body fun v => p.H.build (p.L a P m s v) (p.R a P m v)

def probe (p : Plan) (a : Menus) (P : Prefixes) (mem : Mem) (i j c m v : Nat) :=
  let low := p.b.num*p.H.body
  let r := view (view (view mem (m*(p.b.Z*low))) (c%m*low)) (v*p.H.body)
  p.H.query p.charge (p.L a P m (c%m) v) (p.R a P m v) r i j

def best (p : Plan) (a : Menus) (P : Prefixes) (mem : Mem) (i j c m : Nat) (debt : Vec) :=
  Directory.champion (fun v =>
    if debt v < (p.probe a P mem i j c m v).val.toNat then p.b.earn c v+1 else 0) p.b.num

theorem best_eq {p : Plan} {a : Menus} {i j m : Nat} {P : Prefixes} {mem : Mem}
    (h : p.Valid a) (hi : i < p.b.Q) (hj : j < p.b.Q) (hp : 0 < m) (hm : m < p.b.Z)
    (hx : Agrees p.slots mem (p.store a P)) (c : Nat) (debt : Vec) :
    let u := p.b.source (p.localP a P i j)
    p.best a P mem i j c m debt =
      p.b.best u (p.b.prodImage u) i j c m debt (p.b.earn c) := by
  intro u
  apply champion_ext; intro v hv
  have hs := Nat.lt_trans (Nat.mod_lt c hp) hm
  have hu := pack_at (pack_at (pack_at hx hm) hs) hv
  have he : (p.probe a P mem i j c m v).val =
      entry p.b.P.d (p.b.U u m (c%m) v) (p.b.V u m v) i j :=
    (Bulk.Product.preserves (P := p.H) (X := p.L a P m (c%m) v) (Y := p.R a P m v)
      hu (i := i) (j := j) (by rw [p.n]; exact hi) (by rw [p.w]; exact hj) p.charge).1.trans
        (product_eq h hi hj P m (c%m) v)
  have ha : Agrees p.b.prodCells (p.b.prodImage u) (p.b.prodImage u) := fun _ _ => rfl
  have ht := pack_at (pack_at (pack_at ha hm) hs) hv
  have hf : (p.b.probe u (p.b.prodImage u) i j c m v).val =
      entry p.b.P.d (p.b.U u m (c%m) v) (p.b.V u m v) i j :=
    (Bulk.Product.preserves (P := p.b.P) (X := p.b.U u m (c%m) v) (Y := p.b.V u m v)
      ht (i := i) (j := j) (by rw [p.b.hn]; exact hi) (by rw [p.b.hw]; exact hj) Frame.prodTime).1
  rw [he,Frame.scores,hf]

def time (p : Plan) := 512 + p.b.num*(p.H.time p.charge+256) + p.b.E*(16+Frame.prodTime)

def choose (p : Plan) (a : Menus) (P : Prefixes) (mem : Mem) (i j c m : Nat) (debt : Vec) :
    Work Nat :=
  let v := p.best a P mem i j c m debt
  let u := p.b.source (p.localP a P i j)
  let z := p.b.blip u i j c m v
  ⟨(z.val.map (pair p.b.E (p.b.group v))).getD 0,508 +
    total p.b.num (fun d => (p.probe a P mem i j c m d).time+256) + z.time⟩

theorem choose_time (p : Plan) (a : Menus) (P : Prefixes) (mem : Mem) (i j c m : Nat) (debt : Vec) :
    (p.choose a P mem i j c m debt).time ≤ p.time := by
  have hv := total_bound (n := p.b.num) (f := fun d => (p.probe a P mem i j c m d).time+256)
    (a := p.H.time p.charge+256) (by
      intro d _
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _)
        (p.H.query_time _ _ _ _ _ _)) _)
  have ht (v : Nat) (u : Source) : (p.b.blip u i j c m v).time ≤ 4+p.b.E*(16+Frame.prodTime) :=
    Witness.scan_time (f := fun h =>
      ⟨p.b.validKey u i j m c v (pair p.b.E (p.b.group v) h),Frame.prodTime⟩)
      (t := Frame.prodTime) (fun _ => Nat.le_refl _) _
  have := ht (p.best a P mem i j c m debt) (p.b.source (p.localP a P i j))
  dsimp only [choose,time]
  omega

theorem choose_eq {p : Plan} {a : Menus} {i j m : Nat} {P : Prefixes} {mem : Mem}
    (h : p.Valid a) (hi : i < p.b.Q) (hj : j < p.b.Q) (hp : 0 < m) (hm : m < p.b.Z)
    (hx : Agrees p.slots mem (p.store a P)) (c : Nat) (debt : Vec) :
    let u := p.b.source (p.localP a P i j)
    (p.choose a P mem i j c m debt).val =
      (p.b.measure u (p.b.prodImage u) i j c m debt (p.b.earn c)).val := by
  dsimp only [choose,Frame.measure]
  rw [best_eq h hi hj hp hm hx]

end Plan

end RangeMode.Gate
