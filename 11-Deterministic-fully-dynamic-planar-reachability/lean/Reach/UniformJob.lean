module
public import Reach.TermValues

@[expose] public section

/-! A uniform cost judgment. The fixed term and exponent are chosen before the instance. Instances can include arbitrary ghost parameters with no access to them. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

def Task (Γ : Env I) (f : I → X) (a : I → Nat) (p : Term) (c : Nat) :=
  ∀ i, ∃ t, Eval (words (Γ.size i) c) p (Γ.input i) t (put (f i)) ∧ t ≤ bill (Γ.size i) c (a i)

def Makes (Γ : Env I) (f : I → X) (a : I → Nat) := ∃ (p : Term) (c : Nat), Task Γ f a p c

def Quick (Γ : Env I) (f : I → X) := Makes Γ f (fun _ => 0)

def Soft (Γ : Env I) (a b : I → Nat) := ∃ c, ∀ i, a i ≤ bill (Γ.size i) c (b i)

variable {p q : Term}

theorem Task.stronger (h : Task Γ f a p c) (t : c ≤ d) : Task Γ f a p d := by
  intro i
  obtain ⟨u,e,k⟩ := h i
  exact ⟨u,e.widen (words_mono _ t),Nat.le_trans k (bill_mono _ (Nat.le_refl _) t)⟩

theorem Makes.bounded (h : Makes Γ f a) : bounded Γ.size f := by
  obtain ⟨p,c,m⟩ := h
  obtain ⟨d,q⟩ := Γ.small
  refine ⟨max c d,fun i => ?_⟩
  obtain ⟨_,t,_⟩ := m.stronger (Nat.le_max_left c d) i
  exact preserved t ((q i).up (words_mono _ (Nat.le_max_right ..)))

theorem Makes.slow (h : Makes Γ f a) (t : Soft Γ a b) : Makes Γ f b := by
  obtain ⟨p,c,m⟩ := h
  obtain ⟨d,k⟩ := t
  refine ⟨p,c+d+1,?_⟩
  intro i
  obtain ⟨_,e,v⟩ := m i
  exact ⟨_,e.widen (words_mono _ (by omega)),bill_nested v (k i)⟩

theorem Makes.relax (h : Makes Γ f a) (l : ∀ i, a i ≤ b i) : Makes Γ f b :=
  h.slow ⟨0,fun i => Nat.le_trans (l i) (Nat.le_of_lt (billed ..))⟩

theorem Makes.reindex (h : Makes Γ f a) (u : J → I) :
    Makes (Γ.atMap u) (fun j => f (u j)) (fun j => a (u j)) :=
  let ⟨p,c,t⟩ := h
  ⟨p,c,fun j => t (u j)⟩

theorem Makes.on (h : Makes Γ f a) (P : PredV I) :
    Makes (Γ.on P) (fun i => f i.val) (fun i => a i.val) := h.reindex _

theorem Makes.eq (h : Makes Γ f a) (e : ∀ i, put (f i) = put (g i)) : Makes Γ g a := by
  obtain ⟨p,c,t⟩ := h
  exact ⟨p,c,fun i => by rw [←e i]; exact t i⟩

theorem Makes.congr (h : Makes Γ f a) {g : I → X} (e : ∀ i, f i = g i) : Makes Γ g a :=
  h.eq (fun i => congrArg put (e i))

theorem Makes.pair (h : Makes Γ f a) (k : Makes Γ g a) :
    Makes Γ (fun i => (f i,g i)) a := by
  obtain ⟨p,c,v⟩ := h
  obtain ⟨q,d,u⟩ := k
  refine ⟨.both p q,max c d+2,?_⟩
  intro i
  obtain ⟨_,m₁,c₁⟩ := v i
  obtain ⟨_,m₂,c₂⟩ := u i
  exact ⟨_,.both (m₁.widen (words_mono _ (by omega))) (m₂.widen (words_mono _ (by omega))),
    bill_join c₁ c₂ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Makes.follow (h : Makes Γ f a) (p : Term)
    (r : ∃ d, ∀ i, ∃ t, Eval (words (Γ.size i) d) p (put (f i)) t (put (g i)) ∧
      t ≤ bill (Γ.size i) d (a i)) : Makes Γ g a := by
  obtain ⟨q,c,v⟩ := h
  obtain ⟨d,u⟩ := r
  refine ⟨.seq q p,max c d+2,?_⟩
  intro i
  obtain ⟨_,m₁,c₁⟩ := v i
  obtain ⟨_,m₂,c₂⟩ := u i
  exact ⟨_,.seq (m₁.widen (words_mono _ (by omega))) (m₂.widen (words_mono _ (by omega))),
    bill_join c₁ c₂ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Makes.proj (h : Makes Γ f a) {p : Term} (e : ∀ i, Eval 1 p (put (f i)) 1 (put (g i))) :
    Makes Γ g a :=
  h.follow p ⟨0,fun i => ⟨_,(e i).widen (words_pos ..),bill_pos ..⟩⟩

theorem identity (Γ : Env I) : Quick Γ Γ.input :=
  ⟨.pass,0,fun _ => ⟨_,.pass,bill_pos ..⟩⟩

end Reach.Alg
