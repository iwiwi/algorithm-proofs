module

public import Interval.LiveMerge

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention
variable {τ : Domain}


/-- The sparse page is locally constant wherever the truncated full
page is locally constant. -/
def Flat (F M : Picture) (a b : Nat) :=
  ∀ x, a ≤ x → x+1 < b → F x = F (x+1) → M x = M (x+1)

structure Labels (p : Pool) (f : Fresh) (A : List Nat) (a b : Nat) (M : Picture) : Prop where
  ok : ∀ x, a ≤ x → x < b → Good p f (imageOf p A) x (M x)
  flat : Flat (explicitMap p) M a b

/-- Both AVL pages are coalesced, including the blank runs. -/
structure Sheet (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (a b : Nat) (t : Table τ) : Prop where
  full : Page X (explicitMap p) a b t.full
  mask : ∃ M, Page X M a b t.mask ∧ Labels p f A a b M

variable {X : Times τ} {a b c i j : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {F M N : Picture} {z : Out} {t : Table τ}

theorem Flat.restrict (h : Flat F M a b) (ai : a ≤ i) (jb : j ≤ b) :
    Flat F M i j := fun x ix xj => h _ (by omega) (by omega)

theorem Labels.restrict (h : Labels p f A a b M) (ai : a ≤ i) (jb : j ≤ b) :
    Labels p f A i j M :=
  ⟨fun x ix xj => h.ok _ (by omega) (by omega),h.flat.restrict ai jb⟩

theorem Labels.blend (l : Labels p f A a c M) (r : Labels p f A c b N)
    (seam : explicitMap p (c-1) = explicitMap p c → M (c-1) = N c) :
    Labels p f A a b (Rope.blend c M N) := by
  constructor
  · intro x ax xb
    unfold Rope.blend
    split
    · exact l.ok _ ax (by omega)
    · exact r.ok _ (by omega) xb
  · intro x ax xb eq
    simp only [Rope.blend]
    by_cases lo : x+1 < c
    · rw [ite_eq_left (show x < c by omega),ite_eq_left lo]
      exact l.flat _ ax lo eq
    rw [ite_eq_right lo]
    split
    · have h : x+1 = c := by omega
      subst c
      exact seam eq
    · exact r.flat _ (by omega) xb eq

theorem marked_iff : Good p f (imageOf p A) i (some z) ↔
    explicitMap p i = some z ∧ z.last ∈ imageOf p A := by
  unfold explicitMap packed
  rw [Good]
  split
  · simp; rintro rfl; omega
  · simp only [Option.some.injEq]
    constructor
    · exact fun g => ⟨g.1.symm,g.2.2⟩
    · rintro ⟨rfl,m⟩
      exact ⟨rfl,by omega,m⟩

theorem constant_labels (hit : ∀ x, a ≤ x → x < b → explicitMap p x = some z)
    (mem : z.last ∈ imageOf p A) : Labels p f A a b (fun _ => some z) :=
  ⟨fun _ ax xb => marked_iff.mpr ⟨hit _ ax xb,mem⟩,fun _ _ _ _ => rfl⟩

theorem Labels.fiber (l : Labels p f A a b M) {B : Nat} (reg : Regular (scan p) B)
    (bb : b ≤ B+1) (ai : a ≤ i) (ij : i ≤ j) (jb : j < b) (e : scan p i = scan p j) :
    M i = M j := by
  induction ij with
  | refl => rfl
  | @step j ij ih =>
    have mid := fiber_interval reg (Nat.le.step ij) (by omega) e ij (Nat.le_succ _)
    have adj : explicitMap p j = explicitMap p (j+1) := congrArg packed (mid.trans e)
    exact (ih (by omega) mid.symm).trans (l.flat j (Nat.le_trans ai ij) jb adj)

theorem Labels.closed {B : Nat} (l : Labels p f A 0 (B+1) M)
    (reg : Regular (scan p) B) :
    Compact.Closed B p f A ⟨explicitMap p,M⟩ := by
  have v : ValidMask B p f A M := fun _ h => l.ok _ (Nat.zero_le _) (Nat.lt_succ_of_le h)
  refine ⟨⟨fun _ _ => rfl,v⟩,M,v,?_⟩
  intro x xb
  change M x = _
  rw [saturate]
  split
  next yes =>
    obtain ⟨y,yb,eq,m⟩ := yes
    have h : M x = M y := by
      rcases Nat.le_total x y with le|le
      · exact l.fiber reg (Nat.le_refl _) (Nat.zero_le _) le (by omega) eq
      · exact (l.fiber reg (Nat.le_refl _) (Nat.zero_le _) le (by omega) eq.symm).symm
    have g := v x xb
    cases k : M x with
    | none => exact False.elim (m (h.symm.trans k))
    | some z =>
      rw [k,Good] at g
      rw [g.1]
  next no =>
    apply Classical.byContradiction
    intro ne
    exact no ⟨x,xb,rfl,ne⟩

end Interval.Live
