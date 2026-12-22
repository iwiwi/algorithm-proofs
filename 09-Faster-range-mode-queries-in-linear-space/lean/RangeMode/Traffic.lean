module

public import RangeMode.Interaction

@[expose] public section

namespace RangeMode.Mix

/-- Flat pairing with a given low digit radix. -/
def join (B h l : Nat) := h*B+l

theorem join_lt {B H h l : Nat} (hh : h < H) (hl : l < B) :
    join B h l < H*B := by
  have hv := Nat.mul_le_mul_right B hh
  rw [Nat.succ_mul] at hv
  unfold join; omega

theorem join_eq {B x y u v : Nat} (hl : x < B) (hr : y < B)
    (he : join B u x = join B v y) : u = v ∧ x = y := by
  have h : u = v := by
    by_cases hv : u < v
    · have := join_lt hv hl; unfold join at *; omega
    by_cases hu : v < u
    · have := join_lt hu hr; unfold join at *; omega
    omega
  subst u
  exact ⟨rfl,Nat.add_left_cancel he⟩

def interleave (ps : Parts) (side : Component → Bool) (X Y Z : Data) :=
  ∀ T ∈ ps, T.value Z = if side T then T.value X else T.value Y

/-- Each probe has one of M communication transcripts. If two inputs
use the same one at that address, then crossing the component vectors
cannot change its answer. This is the rectangle property of protocols
whose output is known to both parties. -/
structure Store (ps : Parts) (M : Nat) where
  read : Data → Nat → Nat
  msg : (Component → Bool) → Data → Nat → Nat
  small : ∀ side D i, msg side D i < M
  rect : ∀ side X Y Z i, interleave ps side X Y Z →
      msg side X i = msg side Y i → read X i = read Y i ∧ read X i = read Z i

/-- The common case of a bounded message from each side. Each message
is computed from only its side's component outputs. -/
structure TwoMessages (ps : Parts) (W : Nat) where
  read : Data → Nat → Nat
  send : (Component → Bool) → Data → Nat → Nat
  small : ∀ side D i, send side D i < W
  localOnly : ∀ side D E, (∀ T ∈ ps, side T = true → T.value D = T.value E) →
    send side D = send side E
  combine : (Component → Bool) → Nat → Nat → Nat → Nat
  correct : ∀ side D i,
    read D i = combine side i (send side D i) (send (fun T => !(side T)) D i)

def TwoMessages.store {ps : Parts} {W : Nat} (A : TwoMessages ps W) : Store ps (W*W) where
  read := A.read
  msg side D i := join W (A.send side D i) (A.send (fun T => !(side T)) D i)
  small _ _ _ := join_lt (A.small _ _ _) (A.small _ _ _)
  rect side X Y Z i h he := by
    obtain ⟨hl,hr⟩ := join_eq (A.small _ _ _) (A.small _ _ _) he
    have hx : A.send side Z = A.send side X := by
      apply A.localOnly
      intro T ht hg; rw [h T ht,ite_eq_left hg]
    have hy : A.send (fun T => !(side T)) Z = A.send (fun T => !(side T)) Y := by
      apply A.localOnly
      intro T ht hg; simp at hg
      rw [h T ht,ite_eq_right (by simp [hg])]
    rw [A.correct side X,A.correct side Y,A.correct side Z,hx,hy,hl,hr]
    exact ⟨rfl,rfl⟩

/-- A query plan is an adaptive decision tree that reads the index.
The budget also defines behavior for paths which exceed the cap. -/
def ask (read : Nat → Nat) : Nat → Component → Nat
  | _, .stop z => z
  | 0, .get _ _ => 0
  | t+1, .get i f => ask read t (f (read i))

namespace Store
variable {ps : Parts} {M : Nat} (A : Store ps M)

def transcript (side : Component → Bool) (D : Data) : Nat → Component → Nat
  | _, .stop _ => 0
  | 0, .get _ _ => 0
  | t+1, .get i f =>
      join M (transcript side D t (f (A.read D i))) (A.msg side D i)

theorem bound (hm : 0 < M) (side : Component → Bool) (D : Data)
    (t : Nat) (T : Component) : A.transcript side D t T < M^t := by
  induction t generalizing T with
  | zero => cases T <;> simp [transcript]
  | succ t ih =>
    cases T with
    | stop => exact Nat.pow_pos hm
    | get i f =>
      rw [Nat.pow_succ,transcript]
      exact join_lt (ih _) (A.small _ _ _)

theorem rectangle {side : Component → Bool} {X Y Z : Data} (h : interleave ps side X Y Z)
    {t : Nat} {T : Component} (he : A.transcript side X t T = A.transcript side Y t T) :
    ask (A.read X) t T = ask (A.read Y) t T ∧
    ask (A.read X) t T = ask (A.read Z) t T := by
  induction t generalizing T with
  | zero => cases T <;> exact ⟨rfl,rfl⟩
  | succ t ih =>
    cases T with
    | stop => exact ⟨rfl,rfl⟩
    | get i f =>
      rw [transcript,transcript] at he
      obtain ⟨hn,hm⟩ := join_eq (A.small side X i) (A.small side Y i) he
      obtain ⟨hy,hz⟩ := A.rect side X Y Z i h hm
      rw [← hy] at hn
      simp only [ask,← hy,← hz]
      exact ih hn

end Store
end RangeMode.Mix
