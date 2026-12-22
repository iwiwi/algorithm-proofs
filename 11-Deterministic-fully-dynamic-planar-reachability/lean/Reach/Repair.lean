module
public import Reach.RepairWork

@[expose] public section

/-! Build the root by importing compatible subtrees from a bank
and running the signed merge only at failed lookups. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}

variable {M : E → Rel Nat} {N : J → Rel Nat} {B W : Nat}
    {turn : Signal Nat} {D : PredV Nat} {bank : Cache} {l : Layout}

def Backup (p : Ends Nat E) (d : Ends F E) (r : Dart E → Dart E) (L : List E)
    (M : E → Rel Nat) (B W : Nat) (bank : Cache) :=
  ∀ l z, bank l z → ∃ (P : Panel p d r L) (h : Archive M B W P),
    h.layout = l ∧ h.records = z

def cached (bank : Cache) (l : Layout) := ∃ z, bank l z
def intact (bank : Cache) (D : PredV Nat) (l : Layout) :=
  freeOf l.area D ∧ cached bank l

open Classical in
noncomputable def fee (bank : Cache) (D : PredV Nat) : Layout → Nat
  | .leaf a => if intact bank D (.leaf a) then 0 else 1
  | .fork a k => if intact bank D (.fork a k) then 0 else
      fee bank D (k false) + fee bank D (k true) + 1

theorem shared_free (a : intact bank D l) : fee bank D l = 0 := by
  cases l <;> rw [fee,ite_eq_left a]

def Repaired (q : Ends Nat J) (c : Ends K J) (s : Dart J → Dart J) (A : List J)
    (N : J → Rel Nat) (B W : Nat) (bank : Cache) (D : PredV Nat) (l : Layout) :=
  ∃ (P : Panel q c s A) (h : Archive N B W P) (visits cost : Nat),
    h.layout = l ∧ Repair bank h (fee bank D l) visits cost

variable [DecidableEq E] [DecidableEq J]
    (patch : LocalPatch p q r s M N u D turn)
    (old : Backup p d r L M B W bank) (whole : ∃ t : List K, Universe t)
def inside (a f : Signal Nat) := ∀ x, a x = true → f x = true

def imports (q : Ends Nat J) (c : Ends K J) (s : Dart J → Dart J) (A : List J)
    (N : J → Rel Nat) (B W : Nat) (z : Entries) (l : Layout) :=
  ∃ (P : Panel q c s A) (h : Archive N B W P) (b : Bool), h.layout = l ∧
    h.records = z.map (reflect b)

def Accessible (q : Ends Nat J) (c : Ends K J) (s : Dart J → Dart J) (A : List J)
    (N : J → Rel Nat) (B W : Nat) (bank : Cache) (D : PredV Nat) (scope : Signal Nat) :=
  ∀ (P : Panel q c s A) l z, Guide B W P l → inside l.area scope →
    freeOf l.area D → bank l z → imports q c s A N B W z l

include whole in
theorem access_node (P : Panel p d r L) (h : Archive M B W P) (g : Guide B W S h.layout)
    (off : freeOf h.layout.area D) (z : LocalPatch p q r s M N u D turn) :
    imports q c s A N B W h.records h.layout := by
  have eq := g.root.symm.trans h.layout_area
  rw [h.layout_area] at off
  obtain ⟨o,mark⟩ := choose_witness P
  have change := (z.mirror off eq).observed mark
  obtain ⟨Q,k,a,b⟩ := change.retain h g whole (z.bits off)
  exact ⟨Q,k,_,a,b⟩

variable {scope : Signal Nat}
include patch old whole in
theorem accessible : Accessible q c s A N B W bank D scope := by
  intro P l v g _ off hit
  obtain ⟨R,h,rfl,rfl⟩ := old _ _ hit
  exact access_node whole R h g off patch

omit [DecidableEq E] in
theorem take_record (open' : Accessible q c s A N B W bank D scope)
    (g : Guide B W S l) (range : inside l.area scope) (ok : intact bank D l) :
    Repaired q c s A N B W bank D l := by
  obtain ⟨v,hit⟩ := ok.2
  obtain ⟨Q,k,b,a,e⟩ := open' _ _ v g range ok.1 hit
  refine ⟨Q,k,1,0,a,?_⟩
  rw [shared_free ok]
  exact .share k b v (a.symm ▸ hit) e

omit [DecidableEq E] in
theorem repair_with (open' : Accessible q c s A N B W bank D scope)
    (g : Guide B W S l) (range : inside l.area scope) (dir : Oriented q N) (full : Full c A) :
    Repaired q c s A N B W bank D l := by
  classical
  induction g with
  | @leaf P small slim tiny flat =>
    by_cases used : intact bank D (.leaf P.area)
    · exact take_record open' (.leaf small slim tiny flat) range used
    obtain ⟨t,made⟩ := newLeaf dir small slim flat full
    rw [Repaired,fee,ite_eq_right used]
    exact ⟨P,.leaf t P.edges rfl tiny,_,_,rfl,.leaf _ _ _ _ made⟩
  | @fork P C k small slim join g ih =>
    by_cases used : intact bank D (.fork P.area k)
    · exact take_record open' (.fork small slim join g) range used
    have sub (i) : inside (k i).area scope := by
      rw [(g i).root]
      exact fun x m => range x ((join.all x).mpr ⟨i,m⟩)
    have ih := fun i => ih i (sub i)
    unfold Repaired at ih
    let child := fun i => Classical.choose (ih i)
    let h := fun i => Classical.choose (Classical.choose_spec (ih i))
    have aux (i) : ∃ n t, (h i).layout = k i ∧ Repair bank (h i) (fee bank D (k i)) n t :=
      Classical.choose_spec (Classical.choose_spec (ih i))
    let n := fun i => Classical.choose (aux i)
    let t := fun i => Classical.choose (Classical.choose_spec (aux i))
    have ok (i) : (h i).layout = k i ∧ Repair bank (h i) (fee bank D (k i)) (n i) (t i) :=
      Classical.choose_spec (Classical.choose_spec (aux i))
    have equal (i) : (child i).area = (C i).area :=
      (h i).layout_area.symm.trans ((congrArg Layout.area (ok i).1).trans (g i).root)
    have z : Union P child := join.replace rfl equal
    obtain ⟨tab,made⟩ := newFork dir small slim z h
    rw [Repaired,fee,ite_eq_right used]
    refine ⟨P,.fork tab z h,_,_,?_,Repair.bind tab z h (n := fun i => fee bank D (k i))
      (visit := n) (charge := t) made (fun i => (ok i).2)⟩
    exact congrArg (Layout.fork P.area) (funext (fun i => (ok i).1))

include patch old whole in
theorem repair (g : Guide B W S l) (dir : Oriented q N) (full : Full c A) :
    Repaired q c s A N B W bank D l :=
  repair_with (accessible (scope := l.area) patch old whole) g (fun _ a => a) dir full

end Reach.Tape
