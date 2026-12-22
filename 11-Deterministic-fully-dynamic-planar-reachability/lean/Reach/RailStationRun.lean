module
public import Reach.RailStation

@[expose] public section

/-! The complete merge at one station, including construction of the signed inputs from child summaries. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}
variable {a b c h R : I → Nat} {f : I → Signal Nat} {D : I → Tree Plan}
  {w : I → Plan} {t : I → Ref}
noncomputable section

structure Allow (S T k i) (a : Nat) : Prop where
  self : border S T k i ≤ a
  cards : (record S T k i).2.1.length ≤ 12 + 2*a
  subs : ∀ n ∈ children S T k i, border S T (k-1) n ≤ a

theorem Ready.volume_allow {S T R k i} (q : Ready S T R) :
    Allow S T k i (volume S T k i) :=
  ⟨fringe_le ..,Nat.le_trans (cost_cards ..) (Nat.le_add_left ..),
    fun _ h => Nat.le_trans (fringe_le ..) (q.smaller h)⟩

theorem Ready.mass_allow {S T R k i} (q : Ready S T R) (m : present S T k i) :
    Allow S T k i (mass S T k i + baseFee R) := by
  have l (n) (e : n ∈ children S T k i) :=
    Nat.le_trans (q.borders (q.valid e)) (Nat.add_le_add_right (q.below e) _)
  exact ⟨q.borders m,q.fee m l,l⟩

def Resident (Γ : Env I) (S : I → Foil.Sheet) (T : I → Foil.Tags) (R k i : I → Nat)
    (f : I → Signal Nat) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → Nat), Link Γ Δ π →
    (∀ j, x j ∈ children (S (π j)) (T (π j)) (k (π j)) (i (π j))) →
    Quick Δ x →
    Station Δ (fun j => S (π j)) (fun j => T (π j)) (fun j => R (π j))
      (fun j => k (π j)-1) x ∧
    Quick Δ (fun j => build (S (π j)) (T (π j)) (f (π j)) (k (π j)-1) (x j))

namespace Station
variable (q : Station Γ S T R k i) (rd : Resident Γ S T R k i f)
include q rd

theorem job_read : Quick Γ (fun x => job (S x) (T x) (f x) (k x) (i x)) := by
  apply q.data.second.first.pair
  refine (q.refs_few.map (m:=fun x c => (c.2,build (S x) (T x) (f x) (k x-1) c.1)) ?_).read
  intro J Δ π x p h t
  exact t.second.pair (rd _ _ _ p (fun _ => reference (h _)) t.first).2

theorem price (l : ∀ x, Allow (S x) (T x) (k x) (i x) (a x)) :
    Soft Γ (fun x => Weld.price (job (S x) (T x) (f x) (k x) (i x))) a := by
  have b : Soft Γ (fun x => (record (S x) (T x) (k x) (i x)).2.1.length) a :=
    ((tinyConst _ 12).times a).weaken (by intro x; have := (l x).cards; omega)
  have t : Soft Γ (fun x => tally
      (fun n => Sweeps.length (build (S x) (T x) (f x) (k x-1) n))
      (children (S x) (T x) (k x) (i x))) a := by
    apply Soft.few q.few
    intro J Δ π x p h w
    exact ((rd _ _ _ p h w).1.built (fun j => f (π j))).2.boost (fun j => (l _).subs _ (h j))
  apply (b.plus t).weaken
  intro x
  simp only [Weld.price,job,task,Alg.tally,List.map_map,List.length_map,←refs,Function.comp_def,
    Nat.le_refl]

theorem run (fread : Access Γ f) (l : ∀ x, Allow (S x) (T x) (k x) (i x) (a x)) :
    Makes Γ (fun x => build (S x) (T x) (f x) (k x) (i x)) a := by
  have h x := (q.good x).canonical (q.live x) (f x)
  let G x := (h x).choose
  let B x := (h x).choose_spec.choose
  have z := q.refs_few.count.word
  have u := Weld.make_merge (G:=G) (T:=B) (S:=fun x => page (S x) (T x) (k x) (i x))
    (q.job_read rd) fread (z.le (by intro; simp [job,task])) q.seats
    (fun x => (h x).choose_spec.choose_spec)
  simp only [unfold_build]
  exact u.work.slow ((q.price rd l).plus (Soft.point (fun x => Nat.le_succ_of_le
    (Nat.le_trans ((q.good x).fit (q.live x)) (l x).self))))
end Station

end

end Reach.Rails
