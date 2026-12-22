module
public import Reach.SplicedKeys

@[expose] public section

/-! Exact incidence maps after an insertion in a face, between components, and at an isolated endpoint. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
variable {A B : Type} {s : Rig A} {p : A → Fin n} {r : Key n → Key n}
variable {u v e : Key n}

theorem RayMap.pendant (l : RayMap s p G r) (m : Missing G x y)
    (i : A) (w : locates (pendant s i) (extend p x y)) :
    RayMap (pendant s i) (extend p x y) (attach G x y)
      (joinAt x y (seen s p i) (y,x) r) := by
  refine ⟨w,l.name_unique m rfl,l.edges rfl x y,?_⟩
  intro z
  let f := seen (s.union seed) (extend p x y)
  have inj : Inject f := l.name_unique m rfl
  change f (trade (.inl i) (.inr false) ((s.union seed).r z)) =
    trade (y,x) (y,x) (trade (seen s p i) (x,y) (fixNew x y r (f z)))
  rw [image_trade f inj,same_trade]
  exact congrArg _ (l.pair_order m z)

theorem RayMap.chord (l : RayMap s p G r) (m : Missing G x y)
    (i j : A) (w : locates (chord s i j) (extend p x y)) :
    RayMap (chord s i j) (extend p x y) (attach G x y)
      (joinAt x y (seen s p i) (seen s p j) r) := by
  refine ⟨w,l.name_unique m rfl,l.edges rfl x y,?_⟩
  intro z
  let f := seen (s.union seed) (extend p x y)
  have inj : Inject f := l.name_unique m rfl
  change f (trade (.inl j) (.inr true)
    (trade (.inl i) (.inr false) ((s.union seed).r z))) =
    trade (seen s p j) (y,x) (trade (seen s p i) (x,y) (fixNew x y r (f z)))
  rw [image_trade f inj,image_trade f inj]
  exact congrArg (trade (seen s p j) (y,x)) (congrArg (trade (seen s p i) (x,y))
    (l.pair_order m z))

theorem seed_rays (m : x ≠ y) (r : Key n → Key n) :
    RayMap seed (Wagner.ends x y) (attach (fun _ _ => False) x y)
      (joinAt x y (x,y) (y,x) r) := by
  refine ⟨seed_star m,?_,?_,?_⟩
  · rintro (_|_) (_|_) eq <;> first | rfl | exact (m (congrArg Prod.fst eq)).elim |
        exact (m (congrArg Prod.fst eq.symm)).elim
  · intro e
    constructor
    · rintro ⟨_|_,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
      exact .inr (.inr ⟨rfl,rfl⟩)
    rintro (h|⟨t,u⟩|⟨t,u⟩)
    · contradiction
    · exact ⟨false,Prod.ext t.symm u.symm⟩
    exact ⟨true,Prod.ext t.symm u.symm⟩
  rintro (_|_) <;> simp [joinAt,same_trade,fixNew,seen,seed,Wagner.ends]

theorem split_chord [Listed A] (k : locates s p)
    {i j} (l : p i = x) (u : p j = y) (n : x ≠ y) (e : s.mass + 8 ≤ s.score) :
    locates (chord s i j) (extend p x y) ∧ (chord s i j).flat := by
  have all (v z) (w : p v = Wagner.ends x y z) : p v = x ∨ p v = y := by
    cases z
    · exact .inl w
    exact .inr w
  obtain ⟨d,t⟩ := star_twice k (seed_star n) l (show Wagner.ends x y false = x from rfl)
    u (show Wagner.ends x y true = y from rfl) n all
  refine ⟨t,?_⟩
  let f := s.union seed
  let g := pendant s i
  let h := chord s i j
  have gr : cycles g.r + 1 = cycles f.r := join_count f.perm (s.sep_l seed i false)
  have gf : cycles g.face + 1 = cycles f.face := join_count f.face_inj (s.sep_face seed i false)
  have hr : cycles h.r + 1 = cycles g.r := join_count g.perm d
  have hf : cycles g.face ≤ cycles h.face + 1 := by
    have e := after_turn (f:=h.face) h.face_inj (.inl j) (.inr true)
    change cycles (turn (turn g.face (.inl j) (.inr true)) (.inl j) (.inr true))
      ≤ cycles h.face + 1 at e
    rwa [turn_twice] at e
  have sum : f.score = s.score + seed.score := s.score_union seed
  have m : h.mass = s.mass + seed.mass := s.mass_union seed
  have z := seed_flat
  change h.flat
  unfold Rig.flat Rig.score at z ⊢
  unfold Rig.score at e sum
  omega

end Reach.Rotation
