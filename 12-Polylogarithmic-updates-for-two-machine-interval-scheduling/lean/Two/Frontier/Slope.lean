module
public import Two.Frontier.Derivative

@[expose] public section

namespace Two

/-- The ordinary action and its one-erasure envelope. -/
structure Duo where
  f : Int → Int
  d : Int → Int

namespace Duo

def ofJobs (P : Int) (s : List Job) : Duo := ⟨first P s, capped P s⟩

def cat (a b : Duo) : Duo :=
  ⟨fun x => b.f (a.f x), fun x => max (b.f (a.d x)) (b.d (a.f x))⟩

structure Ok (P : Int) (a : Duo) : Prop where
  base : Circle P a.f
  high : Circle P a.d
  le : ∀ x, a.f x ≤ a.d x
  gap : ∀ {x y}, a.f x < a.f y → a.d x ≤ a.f y

variable {P : Int} {A B a b : Duo} {s t : List Job}

theorem jobs_ok (hp : 0 < P) (v : Valid s) : (ofJobs P s).Ok P where
  base := (first_lift hp v).circle
  high := by
    have f := first_lift hp v
    have g := diag_lift hp v
    dsimp only [ofJobs]
    constructor
    · intro x y e
      unfold capped
      have := f.mono e
      have := g.mono e
      omega
    · intro x z hz
      unfold capped
      rw [f.shift _ _ hz, g.shift _ _ hz]
      omega
  le := capped_ge hp v
  gap := @fun _ _ => capped_interlace hp v

theorem jobs_cat (hp : 0 < P) (v : Valid (t++s)) :
    ofJobs P (t++s) = (ofJobs P s).cat (ofJobs P t) := by
  unfold ofJobs Duo.cat
  congr 1
  · exact funext (fun _ => first_cat ..)
  · exact funext (capped_cat hp v)

theorem Ok.cat (u : a.Ok P) (v : b.Ok P) : (a.cat b).Ok P where
  base := u.base.cat v.base
  high := by
    dsimp only [Duo.cat]
    constructor
    · intro x y e
      have := v.base.mono (u.high.mono e)
      have := v.high.mono (u.base.mono e)
      omega
    · intro x z hz
      rw [u.base.shift _ _ hz,u.high.shift _ _ hz,v.base.shift _ _ hz,v.high.shift _ _ hz]
      omega
  le x := Int.le_trans (v.le _) (Int.le_max_right ..)
  gap := by
    intro x y e
    change b.f (a.f x) < b.f (a.f y) at e
    have h : a.f x < a.f y := Int.lt_of_not_ge fun t => (Int.not_le_of_gt e) (v.base.mono t)
    exact Int.max_le.mpr ⟨v.base.mono (u.gap h),v.gap e⟩

def through (P : Int) (a b : Duo) (y : Int) := floorOut P a.f (adj P b.f y)

def prev (P : Int) (a : Duo) (z : Int) := floorOut P a.f (z-1)

theorem Ok.through (hp : 0 < P) (u : a.Ok P) (v : b.Ok P) :
    Circle P (Duo.through P a b) :=
  (v.base.adjoint hp).cat (floor_circle hp u.base)

theorem Ok.prev (hp : 0 < P) (u : a.Ok P) : Circle P (Duo.prev P a) := by
  have g : Circle P (fun x => x-1) :=
    ⟨fun h => by omega,fun x d _ => by omega⟩
  exact g.cat (floor_circle hp u.base)

theorem Ok.before (hp : 0 < P) (u : a.Ok P) {x : Int} (le : a.f x < a.d x) :
    Duo.prev P a (a.d x) = a.f x := by
  have q := adj_at hp u.base (a.d x-1)
  have h := u.base.mono ((adj_le hp u.base x (a.d x-1)).mpr (by omega))
  by_cases r : a.f x < a.f (adj P a.f (a.d x-1))
  · have := u.gap r
    omega
  · exact Int.le_antisymm (Int.le_of_not_gt r) h

theorem Ok.last (hp : 0 < P) (u : a.Ok P) (v : b.Ok P) {x : Int}
    (e : b.f (a.f x) < b.f (a.d x)) :
    Duo.through P a b (b.f (a.f x)) = a.f x := by
  let z := adj P b.f (b.f (a.f x))
  have h : a.f x ≤ z := (adj_le hp v.base ..).mpr (Int.le_refl _)
  have l := u.base.mono ((adj_le hp u.base x z).mpr h)
  by_cases k : a.f x < a.f (adj P a.f z)
  · have := v.base.mono (Int.le_trans (u.gap k) (adj_at hp u.base z))
    have q : b.f z ≤ b.f (a.f x) := adj_at hp v.base _
    omega
  exact Int.le_antisymm (Int.le_of_not_gt k) l

end Duo
end Two
