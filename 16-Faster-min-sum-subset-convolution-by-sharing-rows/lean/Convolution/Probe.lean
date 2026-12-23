module

public import Convolution.Share.Delivery
public import Convolution.Dense.Rank

@[expose] public section
set_option autoImplicit false

/-!
One weighted modular probe. The two coefficients may be signed. Input keys,
coefficients and offsets are supplied as data. Prefix length m and ranks i, j,
suffix length d and rank k, and t address bits specify the layout.
-/

namespace MSSC

abbrev Cell := Pair × Mask

/-- Only receivers on this prefix layer are requested. -/
def eligible (a b : Nat) (z : Cell) : Bool :=
  decide (pop (cup z.1.1 z.1.2) = a+b) && broad b z.1

theorem eligible_broad {a b : Nat} {z : Cell} (h : eligible a b z) : broad b z.1 := by
  simp only [eligible,Bool.and_eq_true] at h
  exact h.2

def layer (d k : Nat) := (cube d).filter (fun s => decide (pop s = k))
def cells (m d k : Nat) := cross (rows m) (layer d k)
def parts (d k : Nat) := (layer d k).flatMap splits
def front (m d : Nat) := 3^m * 2^d

variable {m d k : Nat} {z : Cell} {s : Mask} {p : Pair}

@[simp] theorem mem_layer : s ∈ layer d k ↔ s.length = d ∧ pop s = k := by simp [layer]
theorem nodup_layer (d k : Nat) : (layer d k).Nodup := (nodup_cube d).filter _
theorem nodup_cells (m d k : Nat) : (cells m d k).Nodup :=
  nodup_cross (nodup_rows m) (nodup_layer d k)
@[simp] theorem mem_cells : z ∈ cells m d k ↔ z.1 ∈ rows m ∧ z.2.length = d ∧ pop z.2 = k := by
  cases z; simp [cells]
theorem layer_le (d k : Nat) : (layer d k).length ≤ 2^d :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (length_cube d))
theorem cells_le (m d k : Nat) : (cells m d k).length ≤ front m d := by
  rw [cells,length_cross,length_rows]; exact Nat.mul_le_mul_left _ (layer_le ..)
theorem mem_parts :
    p ∈ parts d k ↔ (cup p.1 p.2) ∈ layer d k ∧ Cut p.1 p.2 (cup p.1 p.2) := by
  constructor
  · intro h
    obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp h
    rw [(cut_of_mem hp).union_eq]
    exact ⟨hs,cut_of_mem hp⟩
  · rintro ⟨hs,h⟩; exact List.mem_flatMap.mpr ⟨_,hs,h.mem⟩

theorem parts_row (h : p ∈ parts d k) : p ∈ rows d :=
  mem_rows.mpr ⟨(mem_layer.mp (mem_parts.mp h).1).1,(mem_parts.mp h).2⟩

theorem parts_card (d k : Nat) : (parts d k).length = (layer d k).length * 2^k := by
  rw [parts,length_bind,← mass_const]
  exact mass_congr fun s hs => by rw [length_splits,(mem_layer.mp hs).2]

theorem parts_le (d k : Nat) : (parts d k).length ≤ 3^d := by
  rw [parts,length_bind,layer,mass_filter]
  apply Nat.le_trans (mass_le (g := fun s => 2^pop s) ?_)
  · rw [cube_power]; exact Nat.le_refl _
  intro s _; split <;> simp

structure Probe where
  m : Nat
  i : Nat
  j : Nat
  l : Nat
  d : Nat
  k : Nat
  t : Nat
  addr : t ≤ k
  width : Nat
  wide : t ≤ width
  X : Table
  Y : Table
  Z : Table
  F : Table
  G : Table
  e : Int

namespace Probe

def modulus (j : Probe) := 2^j.width
def domain (j : Probe) := cells j.m j.d j.k
def cost (j : Probe) := area j.d j.width
def base (j : Probe) := front j.m j.d

theorem pos (j : Probe) : 0 < j.modulus := Nat.pow_pos (by decide)
theorem width_ge (j : Probe) : 2^j.t ≤ j.modulus :=
  Nat.pow_le_pow_right (by decide) j.wide
theorem cost_ge (j : Probe) : 2^j.d * j.modulus ≤ j.cost :=
  Nat.le_refl _
theorem addr_cost (j : Probe) : 2^j.t ≤ j.cost :=
  Nat.le_trans j.width_ge (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    j.cost_ge)
theorem scan_le (j : Probe) (h : j.k ≤ j.d) : 3^j.m * 2^j.t ≤ j.base :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_trans j.addr h))

def score (j : Probe) (a : Pair) (r : Pair) (s : Mask) (u : Pair) :=
  j.X (a.1++u.1) + j.Y (a.2++u.2) - j.Z (cup r.1 r.2 ++ s) + j.e
def coeff (j : Probe) (a u : Mask) :=
  if decide (pop a = j.i) && decide (pop u = j.l) then j.F (a++u) else 0
def weight (j : Probe) (a u : Pair) := j.coeff a.1 u.1 * j.G (a.2++u.2)
def matchesAt (j : Probe) (w : Weights) (a r : Pair) (s : Mask) (u : Pair) : Prop :=
  (j.score a r s u + phase w a.1 - phase w r.1) % (j.modulus : Int) = 0
instance (j : Probe) (w : Weights) (a r : Pair) (s : Mask) (u : Pair) :
    Decidable (j.matchesAt w a r s u) := by unfold matchesAt; infer_instance

def item (j : Probe) (w : Weights) (a r : Pair) (s : Mask) (u : Pair) :=
  if j.matchesAt w a r s u then j.weight a u else 0
def shifted (j : Probe) (w : Weights) (D : Mask) (z : Cell) :=
  total (splits z.2) (j.item w (flip D z.1) z.1 z.2)
def mixture (j : Probe) (c : Code) (w : Weights) (z : Cell) :=
  total (cube j.t) (fun v => j.shifted w (shift c v) z)
def wanted (j : Probe) (z : Cell) :=
  total (splits z.2) fun u =>
    if j.score z.1 z.1 z.2 u % (j.modulus:Int) = 0 then j.weight z.1 u else 0
def required (j : Probe) := j.domain.filter (eligible j.i j.j)
def result (j : Probe) := support j.required j.wanted

theorem zero_term {j : Probe} (w : Weights) (h : z ∈ j.domain) :
    j.shifted w (zeros j.m) z = j.wanted z := by
  simp only [shifted,flip_zero (mem_cells.mp h).1,wanted]
  apply total_congr
  intro u _
  simp only [item,matchesAt,Int.add_sub_cancel]

end Probe

variable {A B I J : Type} [Model A] [Model B] {n d k m : I → Nat} {x : I → A} {p : I → Probe}
    {v : I → B} {a : I → Nat} {f : I → Table}

structure Param (n : I → Nat) (x : I → A) (a : I → Nat) where
  fast : Fast n x a
  poly : Poly n a

structure Loaded (n : I → Nat) (x : I → A) (f : I → B → Int) where
  fast : Fast n x f
  short : ShortTable n f

def Param.pull (h : Param n x a) (u : J → I) :
    Param (fun j => n (u j)) (fun j => x (u j)) (fun j => a (u j)) :=
  ⟨h.fast.pull u,h.poly.reindex u⟩

def Param.attach (h : Param n x a) (v : I → B) :
    Param n (fun i => (x i,v i)) a := ⟨h.fast.attach _,h.poly⟩

def Param.known (h : Param n x a) : Known n x a := h.fast.nat h.poly

def Param.add (h : Param n x a) (h' : Param n x d) :
    Param n x (fun i => a i + d i) :=
  ⟨(h.known.add h'.known).fast,h.poly.add h'.poly⟩

def Param.const (x : I → A) (c : Nat) : Param n x (fun _ => c) :=
  ⟨(Known.nat _ _).fast,.const _⟩

def Param.pow2 (h : Param n x a) : Known n x (fun i => 2^a i) :=
  Known.power2 h.fast h.poly

def Param.member (h : Param n x a) (l : I → List B) :
    Param (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => a z.1) :=
  (h.pull Sigma.fst).attach _

namespace Loaded
variable {C : Type} [Model C] {g : I → C → Int}

def pull (h : Loaded n x g) (u : J → I) :
    Loaded (fun j => n (u j)) (fun j => x (u j)) (fun j => g (u j)) :=
  ⟨h.fast.pull u,h.short.pull u⟩

def attach (h : Loaded n x g) (v : I → B) :
    Loaded n (fun i => (x i,v i)) g := ⟨h.fast.attach _,h.short⟩

def read [Sized C] (h : Loaded n x g) {v : I → C} (hv : Known n x v) :
    Known n x (fun i => g i (v i)) := h.fast.read h.short hv

def member (h : Loaded n x g) (l : I → List B) :
    Loaded (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => g z.1) :=
  (h.pull Sigma.fst).attach _

end Loaded

/-- All the data needed by a probe are accessible in the current environment. -/
structure Ready (n : I → Nat) (x : I → A) (q : I → Probe) where
  m : Param n x (fun i => (q i).m)
  i : Param n x (fun i => (q i).i)
  j : Param n x (fun i => (q i).j)
  l : Param n x (fun i => (q i).l)
  d : Param n x (fun i => (q i).d)
  k : Param n x (fun i => (q i).k)
  t : Param n x (fun i => (q i).t)
  width : Param n x (fun i => (q i).width)
  X : Loaded n x (fun i => (q i).X)
  Y : Loaded n x (fun i => (q i).Y)
  Z : Loaded n x (fun i => (q i).Z)
  F : Loaded n x (fun i => (q i).F)
  G : Loaded n x (fun i => (q i).G)
  e : Known n x (fun i => (q i).e)

def Ready.pull (h : Ready n x p) (u : J → I) :
    Ready (fun j => n (u j)) (fun j => x (u j)) (fun j => p (u j)) :=
  ⟨h.m.pull u,h.i.pull u,h.j.pull u,h.l.pull u,h.d.pull u,h.k.pull u,h.t.pull u,h.width.pull u,h.X.pull u,h.Y.pull u,h.Z.pull u,
    h.F.pull u,h.G.pull u,h.e.pull u⟩

def Ready.attach (h : Ready n x p) (v : I → B) : Ready n (fun i => (x i,v i)) p :=
  ⟨h.m.attach v,h.i.attach v,h.j.attach v,h.l.attach v,h.d.attach v,h.k.attach v,h.t.attach v,h.width.attach v,h.X.attach v,h.Y.attach v,h.Z.attach v,
    h.F.attach v,h.G.attach v,h.e.attach v⟩

def Ready.member (h : Ready n x p) (l : I → List B) :
    Ready (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => p z.1) :=
  (h.pull Sigma.fst).attach _

def Ready.modulus (h : Ready n x p) : Known n x (fun i => (p i).modulus) :=
  h.width.pow2

theorem Ready.cost (h : Ready n x p) : Small n (fun i => (p i).cost) :=
  area_small h.d.poly h.width.poly

theorem short_front (pm : Poly n m) (pd : Poly n d) : Small n (fun i => front (m i) (d i)) :=
  ((Small.const 3).pow pm).mul (Small.pow2 pd)

theorem Ready.base (h : Ready n x p) : Small n (fun i => (p i).base) :=
  short_front h.m.poly h.d.poly

def layer_work (hd : Param n x d) (hk : Known n x k) :
    Batch n x (fun i => layer (d i) (k i)) (fun i => 2^d i) :=
  (hd.fast.cube hd.poly).filter (f := fun i s => decide (pop s = k i))
    (((ShortRows.cube hd.poly).arg x).pop.eq (hk.member _))

theorem ShortRows.layer (pd : Poly n d) (k : I → Nat) :
    ShortRows n (fun i => MSSC.layer (d i) (k i)) := (ShortRows.cube pd).filter _

def cells_work (hm : Param n x m) (hd : Param n x d) (hk : Known n x k) :
    Batch n x (fun i => cells (m i) (d i) (k i)) (fun i => front (m i) (d i)) := by
  apply ((hm.fast.rows hm.poly).grow
    (.by_le fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))).cross
    ((layer_work hd hk).grow (.by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  exact .by_le fun _ => by rw [length_rows]; exact Nat.mul_le_mul_left _ (layer_le ..)

theorem ShortRows.cells (pm : Poly n m) (pd : Poly n d) (k : I → Nat) :
    ShortRows n (fun i => MSSC.cells (m i) (d i) (k i)) :=
  (ShortRows.rows pm).cross (.layer pd k)

def Known.eligible {z : I → Cell} (h : Known n x z) (g : Known n x a) (r : Known n x d) :
    Fast n x (fun i => MSSC.eligible (a i) (d i) (z i)) :=
  ((h.fst.fst.cup h.fst.snd).pop.eq (g.add r)).and (r.broad h.fst)

def Ready.domain (h : Ready n x p) : Batch n x (fun i => (p i).domain) (fun i => (p i).base) :=
  cells_work h.m h.d h.k.known

theorem Ready.shortCells (h : Ready n x p) : ShortRows n (fun i => (p i).domain) :=
  .cells h.m.poly h.d.poly _

def Ready.required (h : Ready n x p) :
    Batch n x (fun i => (p i).required) (fun i => (p i).base) :=
  h.domain.filter (f := fun i => eligible (p i).i (p i).j) ((h.shortCells.arg x).eligible (h.i.known.member _) (h.j.known.member _))

theorem Ready.shortRequired (h : Ready n x p) : ShortRows n (fun i => (p i).required) :=
  h.shortCells.filter (fun i => eligible (p i).i (p i).j)

def parts_work (hd : Param n x d) (hk : Known n x k) :
    Batch n x (fun i => parts (d i) (k i)) (fun i => 2^d i + (parts (d i) (k i)).length) := by
  apply ((layer_work hd hk).grow (.by_le fun _ => Nat.le_add_right _ _)).flat
    (f := fun _ => splits) (w := fun _ s => 2^pop s) ((ShortRows.layer hd.poly k).arg x).splits
  exact .by_le fun i => by simp only [parts,length_bind,length_splits]; exact Nat.le_add_left _ _

theorem ShortRows.parts (pd : Poly n d) (k : I → Nat) :
    ShortRows n (fun i => MSSC.parts (d i) (k i)) :=
  ShortRows.flat (xs := fun i => MSSC.layer (d i) (k i)) (f := fun _ => MSSC.splits)
    (ShortRows.splits (ShortRows.layer pd k))

end MSSC
