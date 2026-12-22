module
public import Planar.SShore

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece Credit QQuota RAlert
open scoped Classical

def Deck.revised (d : Deck) (e : d.b.p.D) (v : Nat) (l : v ≤ d.fee) : Deck :=
  {d with
    b := {d.b with w := set d.b.w e v}
    bd := by
      intro x;change (set d.b.w e v) x ≤ d.fee;unfold set;split;exact l;exact d.bd _}

namespace Shore
variable (a : Shore) (e : a.D) (v : Nat) (l : v ≤ a.d.fee)
    (P : a.Selection) (u : a.U) (x : a.R)

def revised : Shore := ⟨a.d.revised e v l,a.z,a.pos,a.j,a.hole⟩
abbrev tail := a.d.b.p.A.vertex e
abbrev tip := a.d.b.p.A.End e
abbrev weight := a.d.b.c.weight a.d.b.w
def choice (u : a.U) := a.join u (a.tail e)
def alarm : a.Selection := signal a.line a.B a.addr a.weight a.price e (a.choice e)
def survivors : a.Selection := fun u => QQuota.keep (P u) (a.alarm e u)
def lost : a.Selection := fun u => QQuota.drop (P u) (a.alarm e u)
def replace : a.Selection := (a.revised e v l).direct (a.survivors e P)
def gained : a.Selection := fun u x => a.replace e v l P u x ∧ ¬a.survivors e P u x
def pending (P : a.Selection) : a.Selection := fun u => a.need u (P u)
def work (P : a.Selection) : Nat := a.massOf (fun u x => a.direct P u x ∧ ¬P u x) + a.massOf (a.pending P)
def loadStep := a.massOf (a.lost e P) + (a.revised e v l).work (a.survivors e P)
def limit := a.d.rows.size * a.g
def credit (P : a.Selection) := 2*(a.limit - a.massOf P)
def charge := 3*(5*a.d.rows.size+a.H*a.g) + a.d.rows.size

theorem correct (up : a.d.b.w e ≤ v) (ok : ¬a.alarm e u x) (s : a.V) (m : s ∈ a.points u) :
    a.price s (a.addr x) = (a.revised e v l).price s (a.addr x) := by
  have b := QPiece.rise a.d.b.c a.d.b.w e v up
  apply a.d.b.model.E.keep (a.revised e v l).d.b.model.E b.up
  intro d k
  apply b.fixed
  rintro rfl
  obtain ⟨i,h,rfl⟩ := (a.points_iff u s).mp m
  exact ok (RAlert.detect a.d.b.model a.line a.B (x:=a.choice d)
    (a.meeting _ _) ⟨i,h,k⟩)

theorem same (up : a.d.b.w e ≤ v) (ok : ¬a.alarm e u x) :
    a.keyAt u x = (a.revised e v l).keyAt u x := by
  have b := a.correct e v l u x up ok
  unfold keyAt label
  exact congr (congrArg Nat.sub (congrArg (a.d.ceiling + ·) (b _ (a.point_mem _ _ (a.B.at_lo u)))))
    (b _ (a.point_mem _ _ (a.B.at_hi u)))

theorem retain (up : a.d.b.w e ≤ v) (k : a.Capped P) :
    (a.revised e v l).Capped (a.survivors e P) :=
  fun u => quota_keep a.ix ((a.revised e v l).keyAt u) (P u) (a.alarm e u) (k u)
    (fun x => a.same e v l u x up)

theorem kept (up : a.d.b.w e ≤ v) (k : a.Capped P) (h : a.survivors e P u x) :
    a.replace e v l P u x := contains _ _ _ (a.retain e v l P up k u) h

theorem lost_bound (k : a.Capped P) : a.massOf (a.lost e P) ≤ 5*a.d.rows.size + a.H*a.g := by
  refine RAlert.deletion a.d.b.model a.line a.B a.ix a.addr (d:=e)
    (a:=a.choice e) (fun u => a.meeting u _) P ?_
  intro t b
  let T x := P t x ∧ name a.line a.B a.price t (a.addr x) = b
  by_cases y : ∃ x, T x
  · obtain ⟨r,h,j⟩ := y
    exact Nat.le_trans (a.ix.count_le (fun x u => ⟨u.1,
      (a.same_label t (a.addr x) (a.addr r)).mpr (u.2.trans j.symm)⟩)) (k t (a.keyAt t r))
  · have z : a.ix.count T = 0 := by apply a.ix.zero;exact fun x h => y ⟨x,h⟩
    exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)

theorem balance (up : a.d.b.w e ≤ v) (k : a.Capped P) :
    a.massOf P + a.massOf (a.gained e v l P) =
      a.massOf (a.replace e v l P) + a.massOf (a.lost e P) := by
  unfold massOf
  rw [←total_add,←total_add]
  apply total_congr
  intro t _
  exact conservation a.ix ((a.revised e v l).keyAt t) (P t) (a.alarm e t)
    (a.retain e v l P up k t)

theorem work_bound : a.work P ≤
    2*a.massOf (fun u x => a.direct P u x ∧ ¬P u x)+a.d.rows.size := by
  let r u x := a.direct P u x ∧ ¬P u x
  have h : a.massOf (a.pending P) ≤ a.massOf r + a.massOf a.failed := by
    unfold massOf;rw [←total_add]
    exact total_le _ _ _ (fun u _ => a.ix.many (fun x => a.required u x P))
  have y := a.failures
  change a.massOf r + _ ≤ 2*a.massOf r + _
  omega

theorem work_cap : a.work P ≤ 2*a.limit := by
  unfold work limit;rw [Nat.two_mul]
  exact Nat.add_le_add (a.first_limit _) (a.first_limit _)

theorem cap : a.loadStep e v l P ≤ 3*a.limit := by
  rw [loadStep,show 3*a.limit = a.limit + 2*a.limit by omega]
  exact Nat.add_le_add (a.first_limit _) ((a.revised e v l).work_cap _)

theorem reserve : a.credit P ≤ 2*a.limit := Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem amortized (up : a.d.b.w e ≤ v) (k : a.Capped P) :
    a.loadStep e v l P + (a.revised e v l).credit (a.replace e v l P) ≤
      a.charge + a.credit P := by
  have h := a.balance e v l P up k
  have t := a.lost_bound e P k
  have q : (a.revised e v l).work (a.survivors e P) ≤
      2*a.massOf (a.gained e v l P)+a.d.rows.size :=
    (a.revised e v l).work_bound _
  have m : a.massOf P ≤ a.limit := a.first_limit _
  have n : a.massOf (a.replace e v l P) ≤ a.limit := a.first_limit _
  change a.massOf (a.lost e P) + (a.revised e v l).work (a.survivors e P) +
    2*(a.limit-a.massOf (a.replace e v l P)) ≤ a.charge + 2*(a.limit-a.massOf P)
  unfold charge
  omega

end Shore
end Planar.SCPU
