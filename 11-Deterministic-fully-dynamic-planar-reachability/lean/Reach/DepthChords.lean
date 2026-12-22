module
public import Reach.DepthContour

@[expose] public section

/-! Fresh pairs of the forest map are in bijection with returns. Their two numeric addresses are the tip and the plug. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
namespace Canvas
variable (m : Canvas A E r) (g : View A E) {i j k d : m.X}

def Rep (m : Canvas A E r) (i : m.X) (e : Back A E) :=
  m.p i = tail e ∧ m.toV i = head e

def Carries (m : Canvas A E r) (i : m.X) (e : Back A E) := m.Rep i e ∨ m.Rep (m.s.t i) e

variable {m} {w : m.X → Nat}

theorem Rep.unique (a : m.Rep i e) (b : m.Rep i f) : e=f :=
  back_eq (a.1.symm.trans b.1) (a.2.symm.trans b.2)

theorem Rep.exact (a : m.Rep i e) (b : m.Rep j e) : i=j :=
  m.simple _ _ (a.1.trans b.1.symm) (a.2.trans b.2.symm)

theorem Rep.cannot (a : m.Rep i e) (b : m.Rep (m.s.t i) f) : False := by
  have u := e.property.2.1
  have v := f.property.2.1
  change pre A (head e) < pre A (tail e) at u
  change pre A (head f) < pre A (tail f) at v
  rw [←a.1,←a.2] at u
  rw [←b.1,←b.2,m.opposite] at v
  exact Nat.lt_asymm u v

theorem Rep.fresh (a : m.Rep i e) (g : View A E) : Chords.Fresh m.cut m.s i :=
  ⟨m.cut_off (by rw [a.1,a.2]; exact g.back_free e),m.live _⟩

theorem Carries.same (a : m.Carries i e) (b : m.Carries j e) : j=i ∨ j=m.s.t i := by
  rcases a with a|a <;> rcases b with b|b
  · exact .inl (b.exact a)
  · exact .inr ((m.s.inv j).symm.trans (congrArg _ (b.exact a)))
  · exact .inr (b.exact a)
  exact .inl (m.s.mate (b.exact a))

theorem rep_exists (m : Canvas A E r) (g : View A E) (h : Root A r) (p : inRoot r e) :
    ∃ i, m.Rep i e := m.dart (g.back_local h p)

theorem fresh_back (g : View A E) (h : Chords.Fresh m.cut m.s i) :
    ∃ e, inRoot r e ∧ m.Carries i e := by
  have z : ¬forestG A (m.p i) (m.toV i) := fun v => (m.on_iff i).mpr v h.1
  rcases Nat.le_total (pre A (m.toV i)) (pre A (m.p i)) with l|l
  · let e : Back A E := ⟨(_, _),g.turn_back (m.edge i).2.2 z l⟩
    exact ⟨e,m.within i,.inl ⟨rfl,rfl⟩⟩
  let e : Back A E := ⟨(_, _),g.turn_back (g.symmetric (m.edge i).2.2)
    (fun v => z v.symm) l⟩
  exact ⟨e,m.within (m.s.t i),.inr ⟨rfl,m.opposite _⟩⟩

def cleanPair (m : Canvas A E r) (w : m.X → Nat) (i j : m.X) :=
  Chords.band w i (m.s.t i) j ↔ Chords.band w i (m.s.t i) (m.s.t j)

theorem tip_eq (a : m.Rep i e) : tip (m.label w) e = w i := by
  rw [tip,←a.1,←a.2,m.at_label]

theorem plug_eq (a : m.Rep i e) : plug (m.label w) e = w (m.s.t i) := by
  rw [plug,←a.1,←a.2,←m.at_label w (m.s.t i),m.opposite]; rfl

theorem pair_eq (a : m.Rep i e) (b : m.Rep j f) :
    DF.apart (m.label w) e f ↔ m.cleanPair w i j := by
  rw [DF.apart,tip_eq a,plug_eq a,tip_eq b,plug_eq b]
  rfl

theorem pair_on (a : m.Carries i e) (b : m.Carries j f) (p : DF.apart (m.label w) e f) :
    m.cleanPair w i j := by
  rcases a with a|a <;> rcases b with b|b
  · exact (pair_eq a b).mp p
  · have u := (pair_eq a b).mp p
    rw [cleanPair,m.s.inv] at u; exact u.symm
  · have u := (pair_eq a b).mp p
    rw [cleanPair,m.s.inv,Chords.band_swap,Chords.band_swap (x:=m.s.t j)] at u
    exact u
  have u := (pair_eq a b).mp p
  rw [cleanPair,m.s.inv,m.s.inv,Chords.band_swap,Chords.band_swap (x:=j)] at u
  exact u.symm

end Canvas

end Reach.DF
