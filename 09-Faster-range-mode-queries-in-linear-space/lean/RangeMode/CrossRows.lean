module

public import RangeMode.CrossFlags

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe

def storeSize (p : Grid) := p.groups*p.s.batchSize
def stores (p : Grid) (A : List Nat) := pack p.s.batchSize fun g =>
  p.s.batch (p.seed A) (p.s.data A g)

def base (p : Grid) (a : Mem) (i : Nat) := view a (i/p.s.w*p.s.batchSize)
def row (p : Grid) (a : Mem) (i : Nat) := p.s.get (p.base a i) (i%p.s.w)
def tags (p : Grid) (a : Mem) (i : Nat) := p.s.labels (p.base a i) (i%p.s.w)

theorem row_ok {p : Grid} {a : Mem} {A : List Nat} {i : Nat}
    (hm : Agrees p.storeSize a (p.stores A)) (hi : i < p.Q) :
    p.row a i = p.s.rowsOf A i ∧ p.s.Padded (p.seed A) (p.s.rowsOf A i) (p.tags a i) := by
  have h : Agrees p.s.batchSize (p.base a i) (p.s.batch (p.seed A) (p.s.data A (i/p.s.w))) :=
    pack_at hm (group_lt hi)
  exact ⟨Spec.get_ok (p.s.isSafe A _) h (Nat.mod_lt _ p.s.hw),
    Spec.labels_ok h (Nat.mod_lt _ p.s.hw)⟩

def look (p : Grid) (tab a : Mem) (z t i j : Nat) :=
  p.s.merge t z (p.row a i) (p.row a j) tab (p.tags a i) (p.tags a j)

theorem below {p : Grid} {A : List Nat} {i j : Nat} (hc : p.s.top A i j ≤ p.F) :
    p.s.target p.F A i j = p.s.side A i j := Nat.min_eq_right (Nat.le_trans (p.s.side_le A i j) hc)

theorem look_spec {p : Grid} {tab a : Mem} {A : List Nat} {i j : Nat}
    (ht : Agrees p.s.tabSize tab (p.s.tab (p.seed A)))
    (ha : Agrees p.storeSize a (p.stores A))
    (hij : i ≤ j) (hj : j < p.Q) (hc : p.s.top A i j ≤ p.F) (hn : p.flag A i j = false) :
    let t := p.s.side A i j
    let q := p.look tab a (p.seed A) t i j
    Fits (p.s.valAt A i j) q.val ∧ max t q.val.freq = p.s.top A i j ∧ q.time ≤ 4096*p.s.B := by
  have hw : p.s.w*p.s.w*p.s.faults (p.seed A) (p.s.side A i j)
      (p.s.rowsOf A i) (p.s.rowsOf A j) ≤ p.s.B := by
    rw [flag,Spec.bad,below hc,decide_eq_false_iff_not] at hn
    omega
  obtain ⟨hl,hl'⟩ := row_ok ha (Nat.lt_of_le_of_lt hij hj)
  obtain ⟨hr,hr'⟩ := row_ok ha hj
  simp only [look,hl,hr]
  have h := p.s.proper hij A
  have hx := p.s.sorted A i
  have hy := p.s.sorted A j
  obtain ⟨hf,hg⟩ := Spec.scan_spec h hx hy ht hl' hr'
  have hu := Nat.le_trans hf (upper A _ _ _)
  refine ⟨hf,Nat.le_antisymm (Nat.max_le.mpr ⟨p.s.side_le A i j,hu⟩) ?_,
    Spec.scan_time h hx hy ht hl' hr' hw⟩
  by_cases he : p.s.side A i j < p.s.top A i j
  · obtain ⟨u,hu,v,hv,heq⟩ := Spec.found hij he
    rw [← heq]
    exact hg u hu v hv
  · exact Nat.le_trans (Nat.le_of_not_lt he) (Nat.le_max_left _ _)

def decideBest (p : Grid) (m : Mem) (a : Positions.Access) (n i j t : Nat)
    (q : Work Best) : Work Best :=
  Work.charge (64+q.time) (if t < q.val.freq then ⟨q.val,1⟩ else p.restore m a n i j t)

theorem decideBest_spec {p : Grid} {m : Mem} {A : List Nat} {a : Positions.Access}
    {i j : Nat} {q : Work Best}
    (hm : Agrees p.cells m (p.memory A)) (ha : Positions.Correct A a)
    (hi : i < p.Q) (hj : j < p.Q) (hle : j*p.s.B ≤ A.length)
    (hc : p.s.top A i j ≤ p.F)
    (hq : Fits (p.s.valAt A i j) q.val ∧ max (p.s.side A i j) q.val.freq = p.s.top A i j ∧
      q.time ≤ 4096*p.s.B) :
    let out := p.decideBest m a A.length i j (p.s.side A i j) q
    Opt A (i*p.s.B) (j*p.s.B) out.val ∧ out.time ≤ 5000*p.s.B := by
  have hb := p.s.hb
  simp only [decideBest]
  split
  · exact ⟨⟨hq.1,show q.val.freq = p.s.top A i j by omega⟩,by dsimp only [Work.charge]; omega⟩
  · obtain ⟨hx,hy,hz⟩ := restore_ok hm ha hi hj hle rfl (Nat.le_trans (p.s.side_le A i j) hc)
    exact ⟨⟨hx,Eq.trans hy (show p.s.side A i j = p.s.top A i j by omega)⟩,
      by dsimp only [Work.charge]; omega⟩

end Grid

end RangeMode.Cross
