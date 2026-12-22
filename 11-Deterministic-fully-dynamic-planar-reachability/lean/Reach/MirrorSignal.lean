module
public import Reach.MirrorFlat

@[expose] public section

/-! Voltage witnesses transport along the kept edge names. We
need no relation between the drawings outside the cluster. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

open Signs
variable {M : E → Rel Nat} {N : J → Rel Nat}

theorem actual (same : ∀ e, R.keep e = true → N (u e) = M e) :
    S.relation N = R.relation M := by
  funext x y
  apply propext
  constructor
  · rintro ⟨f,on,arc⟩
    obtain ⟨e,t,rfl⟩ := m.onto f (Panel.present_kept on)
    rw [m.bit t] at on
    rw [same _ on] at arc
    exact ⟨e,on,arc⟩
  · rintro ⟨e,on,arc⟩
    exact ⟨_,(m.bit (Panel.present_kept on)).trans on,by rw [same _ on]; exact arc⟩

theorem transport (t : Signal E) : ∃ v : Signal J, ∀ e, R.keep e = true → v (u e) = t e := by
  classical
  let v := fun f => decide (∃ e, R.keep e = true ∧ u e = f ∧ t e = true)
  refine ⟨v,?_⟩
  intro e h
  apply Bool.eq_iff_iff.mpr
  rw [show v (u e) = true ↔ _ from decide_eq_true_iff]
  exact ⟨fun ⟨f,k,z,r⟩ => m.inj _ _ (Panel.present_kept k) (Panel.present_kept h) z ▸ r,
    fun r => ⟨e,h,rfl,r⟩⟩

theorem voltage {t : Signal E} {v : Signal J} {P : Net Nat}
    (same : ∀ e, R.keep e = true → v (u e) = t e)
    (real : Respects P R.edges p t) : Respects P S.edges q v := by
  intro x y h
  obtain ⟨e,l,k,a⟩ := real _ _ h
  have on := (List.mem_filter.mp l).2
  have touch := Panel.present_kept (R := R) on
  refine ⟨u e,List.mem_filter.mpr ⟨S.page.region.labels _,(m.bit touch).trans on⟩,?_,?_⟩
  · rw [joins,m.ends _ touch]
    exact k
  · rw [same _ on]; exact a

omit m in
theorem key_stable (h : R.area = S.area) : R.key = S.key := by
  unfold Panel.key
  congr
  rw [h]

omit m in
def installed {R : Panel p d r L} {S : Panel q c s A} {u : E → J} {b : Bool}
    (z : Page R S u b) : Panel q c s A := ⟨S.area,R.X,newPins R u b,z⟩

omit m in
theorem recount {z : Page R S u b} (h : Recut R S u b z) : (installed z).count = R.count := by
  rw [← Panel.pin_count,← Panel.pin_count]
  change (z.band false ++ z.band true).length =
    (R.page.band false ++ R.page.band true).length
  rw [h.band,h.band,List.length_append,List.length_append]
  cases b <;> simp [orderList]

variable [DecidableEq E] [DecidableEq J]
theorem revalidate {z : Page R S u b} (h : Recut R S u b z) {B W : Nat} {l : List Arc}
    (same : ∀ e, R.keep e = true → N (u e) = M e)
    (ok : Holds p (R.entry M (R.start B W)) l) :
    Holds q ((installed z).entry N ((installed z).start B W)) l := by
  have small := recount h
  have key : (installed z).start B W = R.start B W :=
    congrArg (addr B W) (key_stable m.area)
  have term : (installed z).term = R.term := congrArg imageOf m.home_eq
  have graph : (installed z).relation N = R.relation M := m.actual same
  refine ⟨?_,?_,?_⟩
  · change l.length ≤ budget (installed z).count
    rw [small]; exact ok.length
  · change limited (installed z).term ((installed z).start B W) (installed z).count l
    rw [term,key,small]; exact ok.labels
  · obtain ⟨P,t,q,r',cert,a⟩ := ok.real
    obtain ⟨v,e⟩ := m.transport t
    refine ⟨P,v,?_,m.voltage e r',?_,fun two => ?_⟩
    · exact q.trans graph.symm
    · change Cert _ _ (installed z).term
      rw [term]; exact cert
    · change z.two = true at two
      obtain ⟨hidden,holes⟩ := a (h.two.symm.trans two)
      exact ⟨m.flat_words h two e hidden,fun i => m.seam h e i (holes _)⟩

end Mirror
end Reach.Tape
