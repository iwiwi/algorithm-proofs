module

public import Interval.CompactPast
public import Interval.EpochTicks

@[expose] public section

/-! From a legal online trace to a compact record of all maintained
transitions at every answer and at the point before each reset.
The archive and the live Direct worker have different charges. -/
namespace Interval.Compact
open Direct Retention
open OrderedKeys (Tree LegalStream)
variable {τ : Domain}

structure Archive (τ : Domain) where
  times : Times τ
  tree : Tree τ
  files : File τ
  cached : Nat

def dump (X : Times τ) (u : Core τ) : Archive τ :=
  let f := save X u.tree u.frames
  ⟨X,u.tree,f,answer X f⟩

def words (r : Archive τ) :=
  8 + 2*r.times.length + 8*r.tree.size + 4*r.files.length +
    4*(jobs r.files).length + 6*cells r.files

structure Sound (w : Params) (xs : Pool τ.T) (a : Archive τ) : Prop where
  size : words a ≤ 13000000000*w.n
  key : ∀ b ∈ a.files, ∀ e ∈ b.cells, e.1+1 < 2^(Direct.height w.w)
  same : (jobs a.files).Perm xs
  cached : MaximumPacking xs a.cached
  reads : ∀ j k b test x, Route a.times none a.tree k b test → x ≤ b →
    let stored := a.files.drop j
    lookup a.times stored k x test =
      scan (image a.times ((arrange (jobs stored)).filter test)) x

def Documented (w : Params) (X : Times τ) (u : Core τ) (xs : Pool τ.T) :=
  Sound w xs (dump X u) ∧ (dump X u).cached = Direct.report u.frames ∧
    BoundedPass (4*w.n) (price X u.tree u.frames) ∧
    cells (dump X u).files ≤ price X u.tree u.frames ∧
    price X u.tree u.frames ≤ 2013265920*w.n

variable {w : Params} {X : Times τ} {u : Core τ} {xs : Pool τ.T}
  {age money : Nat} {s : Direct.Store τ} {es : List (Edit τ.T)}

theorem documented (world : World w X) (active : Direct.Active w X age u xs money)
    (young : age ≤ w.n) : Documented w X u xs := by
  have pass := collection active young
  have charge := active_price active young
  have small := save_items X u.tree u.frames
  have jobsEq := small.1.trans (rfl : Direct.members u.frames = Direct.members u.frames)
  have pm := (List.Perm.of_eq jobsEq).trans active.contents
  obtain ⟨p,c,chain,order,_⟩ := active.ledger
  have uniq : Distinct p := (order.symm.map Job.key).nodup active.valid.1
  have ans := head_eq chain uniq
  refine ⟨⟨?_,?_,pm,?_,?_⟩,ans,pass,small.2.2,charge⟩
  · have len := active.valid.2.1
    have size := active.size
    have frames := (active.layout.age active.room).2
    have pos := w.pos
    unfold World at world
    simp only [dump,words,pm.length_eq,small.2.1]
    omega
  · intro b hb e he
    change b ∈ save X u.tree u.frames at hb
    have bound := active.short young
    have member : ∃ h, b.cells = rows X none u.tree h := by
      generalize u.frames = fs at hb
      induction fs with
      | nil => contradiction
      | cons h fs ih =>
        rw [save,List.mem_cons] at hb
        rcases hb with rfl | tail
        · exact ⟨_,rfl⟩
        · exact ih tail
    obtain ⟨h,eq⟩ := member
    rw [eq] at he
    exact Nat.lt_of_lt_of_le (small_key _ _ _ _ _ he) (Nat.pow_le_pow_right (by decide) bound)
  · simp only [dump,ans]; exact active.answer
  · exact fun j _ _ _ _ route le => every_sheet chain uniq j route le

def Along (w : Params) : Times τ → Direct.Store τ → Pool τ.T → List (Edit τ.T) → Prop
  | X,s,p,[] => Documented w X s.core p
  | X,s,p,e::es =>
    let q := applyEdit p e
    let y := (Direct.advance w s e).state
    Documented w X s.core p ∧
    Documented w (editTimes [e] ++ X) (Direct.stage w s.core e).core q ∧
    Along w (extend y X e) y q es

theorem follow (h : Past w s xs X) (legal : LegalStream w.n xs es) :
    Along w X s xs es := by
  induction es generalizing s xs X with
  | nil =>
    obtain ⟨world,_,active⟩ := h.exists_active
    exact documented world active (Nat.le_of_lt h.young)
  | cons e es ih =>
    obtain ⟨world,_,active⟩ := h.exists_active
    obtain ⟨ok,tail⟩ := legal
    obtain ⟨new,_,after⟩ := before_reset h ok
    exact ⟨documented world active (Nat.le_of_lt h.young),documented new after h.young,
      ih (step_past h ok) tail⟩

/-- In particular there is no extra premise about balance, loads,
widths, validity of a compressed page or legality of a pass. -/
theorem archives (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (v : Valid w.n xs) (h : LegalStream w.n xs es) :
    Along w (poolTimes xs) (Direct.openStore w xs).state xs es :=
  follow (begin_past v) h

/-- This combines two statements for the same trace. The live
peak remains quadratic in the logarithm times capacity. -/
theorem direct_and_archives (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (v : Valid w.n xs) (h : LegalStream w.n xs es) :
    answerChecks (Direct.scheduler τ) w (16384*(w.w+1)^2*(w.n+1))
      xs ((Direct.scheduler τ).init w xs)
      (2048*(w.w+1)^2*(xs.length+1) + 65536*(w.w+1)^3*es.length) es ∧
    Along w (poolTimes xs) (Direct.openStore w xs).state xs es :=
  ⟨Direct.scheduler_cubic τ w xs es v h,archives w xs es v h⟩

/-- The full requested interface, including the sharper opening
term. Width is a capacity parameter only. -/
def Target4 {S : Type} (m : Machine S τ.T) (K : Nat) :=
  ∀ (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T)),
    Valid w.n xs → LegalStream w.n xs es →
    answerChecks m w (K*w.n) xs (m.init w xs)
      (K*(w.w+1)*(xs.length+1) + K*(w.w+1)^3*es.length) es

end Interval.Compact
