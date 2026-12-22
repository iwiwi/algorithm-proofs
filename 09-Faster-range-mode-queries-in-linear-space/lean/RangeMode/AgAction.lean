module

public import RangeMode.AgExactProbe

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def overlay (k : Nat) (v m : Tape) : Tape := fun i => if i<k then v i else m i

theorem overlay_eq {k : Nat} {v m : Tape} (h : EqTo k m v) : overlay k v m=m := by
  funext i
  unfold overlay
  split
  · exact (h i (by assumption)).symm
  rfl

theorem overlay_first (k : Nat) (v m : Tape) : EqTo k (overlay k v m) v :=
  fun _ hi => ite_eq_left hi

theorem overlay_twice (k : Nat) (w v m : Tape) :
    overlay k w (overlay k v m) = overlay k w m := by
  funext i; by_cases h : i<k <;> simp [overlay,h]

theorem overlay_write {k j x : Nat} {v m : Tape} (h : EqTo k m v)
    (hj : j<k) : overlay k (put v j x) m = put m j x := by
  funext i
  unfold overlay put
  by_cases hi : i<k
  · rw [ite_eq_left hi,h i hi]
  rw [ite_eq_right hi,ite_eq_right (by omega)]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {u v : I → Tape} {x y t s n : I → Nat}

def Env.replace (e : Env I) (v : I → Tape) : Env I := {e with m:=v}

def Env.showing (e : Env I) (n : I → Nat) : Env I := {e with seen:=n}

theorem Env.showing_refines (e : Env I) (n : I → Nat) (hv : ∀ i, n i≤e.seen i)
    (hs : ∀ i, e.seen i ≤ (e.a i).hi) :
    Refines (e.showing n) e id :=
  ⟨Nat.le_refl _,fun _ => rfl, hv,fun j _ => hs j,fun _ => EqTo.refl _ _,
    fun j _ _ hr => ⟨hr.regs,hr.mem.weaken (hv j)⟩⟩

theorem Refines.visible (h : Refines e g f) {n : I → Nat}
    (hv : ∀ i, n i≤e.seen i) :
    Refines (e.showing n) (g.showing (fun j => n (f j))) f := by
  refine ⟨h.size,h.same,fun _ => Nat.le_refl _,?_,fun j => (h.mem j).weaken (hv _),?_⟩
  · intro j hr
    change n (f j)≤(g.a j).hi
    rw [h.same]; exact hr
  intro j r m hr
  have hh := h.ready j r (g.m j) ⟨hr.regs,EqTo.refl _ _⟩
  exact ⟨hh.regs,hr.mem.trans ((h.mem j).weaken (hv _))⟩

theorem Env.keep (e : Env I) {n : I → Nat} {v : I → Tape}
    (hv : ∀ i, n i≤e.seen i) (hs : ∀ i, e.seen i ≤ (e.a i).hi)
    (hu : ∀ i, EqTo (n i) (v i) (e.m i)) :
    Refines (e.showing n) (e.replace v) id :=
  ⟨Nat.le_refl _,fun _ => rfl,hv,fun j _ => hs j,hu,
    fun j _ _ hr => ⟨hr.regs,(hr.mem.weaken (hv j)).trans (hu j)⟩⟩

/-- A uniform program which produces a specified memory prefix. Physical
memory outside the prefix is preserved on return. -/
def Act (e : Env I) (v : I → Tape) (t : I → Nat) : Prop :=
  ∀ k ρ, Names e.d k ρ → ∃ (b : Block) (C : Nat), ∀ i r m,
    Ready e i (r ∘ ρ) m → Valid (e.a i).w ⟨0,r,m⟩ →
    ∃ u, Goes (e.a i) b r m u (overlay (e.seen i) (v i) m) (C*(t i+1)) ∧ EqTo k u r

theorem Act.skip (e : Env I) : Act e e.m (fun _ => 0) := by
  intro k ρ _
  refine ⟨.skip,0,?_⟩
  intro i r m hr _
  rw [overlay_eq hr.mem]
  exact ⟨r,Goes.skip.le (Nat.zero_le _),EqTo.refl _ _⟩

theorem Act.congr (h : Act e v t) (he : ∀ i, EqTo (e.seen i) (v i) (u i)) :
    Act e u t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ hp
  refine ⟨b,C,?_⟩
  intro i r m hr hv
  have hvu : overlay (e.seen i) (v i) m = overlay (e.seen i) (u i) m := by
    funext j
    unfold overlay
    split
    · exact he i _ (by assumption)
    rfl
  rw [←hvu]
  exact hb i r m hr hv

theorem Act.atTime (h : Act e v t) (D : Nat) (ht : ∀ i, t i+1 ≤ D*(s i+1)) : Act e v s := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ hp
  refine ⟨b,C*D,?_⟩
  intro i r m hr hv
  obtain ⟨w,gw,ew⟩ := hb _ _ _ hr hv
  exact ⟨w,gw.le (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (ht i)),ew⟩

theorem Act.mono (h : Act e v t) (ht : ∀ i, t i ≤ s i) : Act e v s :=
  h.atTime 1 (fun i => by rw [Nat.one_mul]; exact Nat.succ_le_succ (ht i))

end RangeMode.AG
