module

public import RangeMode.Positions

@[expose] public section

/-! Amortized analysis internal to ONE worst-case query. Each successful
test increases the running lower bound. The proof also permits starting
with a lower bound and no witness if a strict improvement is guaranteed. -/
namespace RangeMode.Fringe

structure Best where
  key : Nat
  freq : Nat
deriving Repr

def Fits (target : Nat → Nat) (b : Best) := b.freq ≤ target b.key

def liftAt (test : Nat → Bool) (x : Nat) : Nat → Best → Work Best
  | 0, b => ⟨b,4⟩
  | n+1, b =>
    if test b.freq then Work.charge 64 (liftAt test x n ⟨x,b.freq+1⟩)
    else ⟨b,64⟩

structure Progress (before : Best) (amount x : Nat) (b : Work Best) : Prop where
  exact : b.val.freq = max before.freq amount
  witness : b.val = before ∨ b.val.key = x ∧ b.val.freq = amount
  time : b.time + 64*before.freq ≤ 64 + 64*b.val.freq

theorem liftAt_spec {test : Nat → Bool} {value fuel : Nat}
    (ht : ∀ k, test k = true ↔ k < value) (x : Nat) (b : Best) (hf : value ≤ b.freq+fuel) :
    Progress b value x (liftAt test x fuel b) := by
  induction fuel generalizing b with
  | zero =>
    rw [liftAt]
    exact ⟨(Nat.max_eq_left hf).symm,Or.inl rfl,by dsimp; omega⟩
  | succ n ih =>
    rw [liftAt]
    split
    · rename_i hl
      have h := (ht _).mp hl
      have p := ih ⟨x,b.freq+1⟩ (by dsimp; omega)
      obtain ⟨he,hw,ht'⟩ := p
      dsimp only at he hw ht'
      constructor
      · dsimp [Work.charge]; omega
      · right
        dsimp [Work.charge]
        rcases hw with hw | hw
        · exact ⟨by rw [hw],by omega⟩
        · exact hw
      · dsimp [Work.charge]; omega
    · rename_i hl
      rw [ht] at hl
      exact ⟨(Nat.max_eq_left (Nat.le_of_not_gt hl)).symm,Or.inl rfl,Nat.le_refl _⟩

def scan (item : Nat → Nat) (test : Nat → Nat → Bool) (n : Nat) :
    Nat → Nat → Best → Work Best
  | _, 0, b => ⟨b,4⟩
  | i, len+1, b =>
    let a := liftAt (test i) (item i) n b
    Work.charge (20+a.time) (scan item test n (i+1) len a.val)

structure Run (target value : Nat → Nat) (i len : Nat) (b : Best) (a : Work Best) : Prop where
  mono : b.freq ≤ a.val.freq
  fits : a.val = b ∨ Fits target a.val
  dominates : ∀ j, i ≤ j → j < i+len → value j ≤ a.val.freq
  time : a.time + 64*b.freq ≤ 4+84*len+64*a.val.freq

theorem Run.sound {target value : Nat → Nat} {i len : Nat} {b : Best} {a : Work Best}
    (h : Run target value i len b a) (hb : Fits target b) : Fits target a.val := by
  rcases h.fits with he | hf
  · rwa [he]
  · exact hf

theorem scan_spec {item : Nat → Nat} {test : Nat → Nat → Bool}
    {target value : Nat → Nat} {i len n : Nat}
    (ht : ∀ j, i ≤ j → j < i+len → ∀ k, test j k = true ↔ k < value j)
    (hu : ∀ j, i ≤ j → j < i+len → value j ≤ target (item j) ∧ value j ≤ n)
    (b : Best) : Run target value i len b (scan item test n i len b) := by
  induction len generalizing i b with
  | zero =>
    rw [scan]
    exact ⟨Nat.le_refl _,Or.inl rfl, fun j h h' => by omega, by simp⟩
  | succ len ih =>
    have he := hu i (Nat.le_refl _) (by omega)
    have hs := liftAt_spec (ht i (Nat.le_refl _) (by omega)) (item i) b
      (Nat.le_trans he.2 (Nat.le_add_left n b.freq))
    let cur := liftAt (test i) (item i) n b
    have hr := ih (i := i+1) (fun j hl hj => ht j (by omega) (by omega))
      (fun j hl hj => hu j (by omega) (by omega)) cur.val
    obtain ⟨hm,hf,hd,hc⟩ := hr
    obtain ⟨h1,h2,h3⟩ := hs
    change cur.val.freq = _ at h1
    change cur.val = b ∨ cur.val.key = item i ∧ cur.val.freq = value i at h2
    change cur.time + 64*b.freq ≤ 64 + 64*cur.val.freq at h3
    let tail := scan item test n (i+1) len cur.val
    rw [scan]
    change Run target value i (len+1) b (Work.charge (20+cur.time) tail)
    constructor
    · dsimp [Work.charge,tail]; omega
    · dsimp [Work.charge,tail]
      rcases hf with heq | hfit
      · rw [heq]
        rcases h2 with hb | ⟨hkey,hfreq⟩
        · exact Or.inl hb
        · right; rw [Fits,hkey,hfreq]; exact he.1
      · exact Or.inr hfit
    · intro j hl hj
      by_cases hx : i = j
      · subst j; dsimp [Work.charge,tail]; omega
      · exact hd j (by omega) (by omega)
    · dsimp [Work.charge,tail]; omega

end RangeMode.Fringe
