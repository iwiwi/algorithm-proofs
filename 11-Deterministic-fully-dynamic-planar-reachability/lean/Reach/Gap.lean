module
public import Reach.Core

@[expose] public section

/-! One-face signatures. The only topology needed in this file is the
explicit noncrossing condition Facial. We do not assume that the emulator
itself has an embedding. -/
namespace Reach
namespace Gap

abbrev Row := Nat → Prop

/-- A witness with end points a,c and two exclusive end points b,d
in alternating cyclic order is forbidden. Both linearizations are included. -/
def Alt (a b c d : Nat) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < a ∧ a < d ∧ d < c)

def Compatible (A B : Row) : Prop :=
  ∀ a b c d, Alt a b c d → A a → B b → ¬ A b → A c → B d → ¬ A d → False

variable {V W : Type}

/-- A fan may use paths with a shared initial segment. -/
def Star (E : Rel V) (U : PredV V) (x y : V) : Prop :=
  ∃ p, Path (fun u v => E u v ∧ U u ∧ U v) p x ∧
       Path (fun u v => E u v ∧ U u ∧ U v) p y ∧ U p

/-- Consequence of putting ordered corners on one face. The function pos
may take arbitrary values off the indicated range. -/
def Facial (E : Rel V) (pos : Nat → V) (k : Nat) : Prop :=
  ∀ a b c d, Alt a b c d → c < k → d < k →
    ∀ U D : PredV V, Star E U (pos a) (pos c) → Star E D (pos b) (pos d) →
    ∃ x, U x ∧ D x

def signature (E : Rel V) (pos : Nat → V) (k : Nat) (p : V) : Row :=
  fun i => i < k ∧ Path E p (pos i)

variable {E : Rel V} {s x t : V}

theorem path_in_region (D : PredV V) (p : Path E x t)
    (h : ∀ z, Path E x z → Path E z t → D z) :
    Path (fun u v => E u v ∧ D u ∧ D v) x t := by
  induction p with
  | nil => exact .nil
  | @step u v p e ih =>
    apply Path.step (ih (fun z hx hz => h z hx (hz.step e)))
    exact ⟨e, h u p (.edge e), h v (p.step e) .nil⟩

theorem paths_from (p : Path E s t) :
    Path (fun u v => E u v ∧ Path E s u ∧ Path E s v) s t :=
  path_in_region (Path E s) p fun _ h _ => h

theorem paths_avoiding (p : Path E x t) (h : ¬Path E s t) :
    Path (fun u v => E u v ∧ ¬Path E s u ∧ ¬Path E s v) x t :=
  path_in_region (fun z => ¬Path E s z) p fun _ _ hz q => h (q.trans hz)

theorem one_gap {pos : Nat → V} {k : Nat} (face : Facial E pos k) (p q : V) :
    Compatible (signature E pos k p) (signature E pos k q) := by
  rintro a b c d order ⟨_,ha⟩ ⟨hb,pb⟩ nb ⟨hc,pc⟩ ⟨hd,pd⟩ nd
  have nb' : ¬Path E p (pos b) := fun h => nb ⟨hb,h⟩
  have nd' : ¬Path E p (pos d) := fun h => nd ⟨hd,h⟩
  obtain ⟨z, pz, nz⟩ := face a b c d order hc hd (Path E p) (fun z => ¬Path E p z)
    ⟨p, paths_from ha, paths_from pc, .nil⟩
    ⟨q, paths_avoiding pb nb', paths_avoiding pd nd', fun pq => nb' (pq.trans pb)⟩
  exact nz pz

def Family {I : Type} (R : I → Row) : Prop := ∀ i j, Compatible (R i) (R j)

theorem transfer {pos : Nat → V} {k : Nat} (face : Facial E pos k)
    (H : Rel W) (q : Nat → W)
    (faithful : ∀ w, ∃ v, ∀ i, i < k → (Path H w (q i) ↔ Path E v (pos i))) :
    Family (signature H q k) := by
  have lift (w : W) : ∃ v, signature H q k w = signature E pos k v := by
    obtain ⟨v, hv⟩ := faithful w
    refine ⟨v, ?_⟩
    funext i
    apply propext
    exact ⟨fun ⟨hi,h⟩ => ⟨hi,(hv i hi).mp h⟩,
           fun ⟨hi,h⟩ => ⟨hi,(hv i hi).mpr h⟩⟩
  intro u v
  obtain ⟨a, ha⟩ := lift u
  obtain ⟨b, hb⟩ := lift v
  rw [ha, hb]
  exact one_gap face a b

variable {A B : Row}

/-- In a pivot subsequence, neither 1010 nor 0101 can occur. -/
theorem pivot_no_alternation (h : Compatible B A) {a b c d : Nat}
    (ord : Alt a b c d) (_ha : A a) (hb : A b) (_hc : A c) (hd : A d)
    (ba : B a) (bb : ¬ B b) (bc : B c) (bd : ¬ B d) : False :=
  h a b c d ord ba hb bb bc hd bd

/-- Every restriction and increasing renumbering preserves compatibility. -/
theorem restrict (h : Compatible A B) (f : Nat → Nat) (k : Nat)
    (inc : ∀ x y, x < y → y < k → f x < f y) :
    Compatible (fun i => i < k ∧ A (f i)) (fun i => i < k ∧ B (f i)) := by
  rintro a b c d ord ⟨_,ha⟩ ⟨hb,pb⟩ nb ⟨hc,pc⟩ ⟨hd,pd⟩ nd
  have o' : Alt (f a) (f b) (f c) (f d) := by
    rcases ord with ⟨ab,bc,cd⟩ | ⟨ba,ad,dc⟩
    · exact Or.inl ⟨inc _ _ ab hb, inc _ _ bc hc, inc _ _ cd hd⟩
    · exact Or.inr ⟨inc _ _ ba (by omega), inc _ _ ad hd, inc _ _ dc hc⟩
  exact h _ _ _ _ o' ha pb (fun t => nb ⟨hb,t⟩) pc pd (fun t => nd ⟨hd,t⟩)

end Gap
end Reach
