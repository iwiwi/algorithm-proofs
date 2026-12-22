module
public import Planar.SBuildChart

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit
open scoped Classical
variable {I : Type} {G : Ctx I} {a : I → Profile} {t : ∀ i, (a i).Offset}
   {j : I → Nat}

namespace Divide

theorem follow (b : G.Basis a) (nz : ∀ i, (a i).L ≠ []) (x : G.Idx j)
    (c : G.Fast (fun i => (a i).chart (t i))) :
    G.Idx (fun i => (a i).e ((a i).picked (t i) (nz i) (j i) (a i).depth 0 (a i).n)) := by
  let n i := (a i).n
  let d i := (a i).depth
  let U := (ctx G d n).extend (chart (a:=a) t nz)
  let Y (s : Slot d n) := nat ((a s.i).e
    ((a s.i).picked (t s.i) (nz s.i) (j s.i) s.k s.a s.z))
  let B := branch (a:=a) t nz
  have r := read b.depth.2 b.n.2
  have h : Access (ctx G d n) U id := (Access.refl _).ext
  have l := (Check.lt (x.pull (access G d n)) r.mid).pull h
  have q : U.Test B := U.here.right.left.empty.same fun _ => Profile.decide_split ..
  let M (s : Slot d n) := if j s.i < mid s then left s else right s
  have hfast : U.Fast Y := by
    refine Paid.quick (whileFast (t:=Slot.k) q (fun s => M s.val) ?_ ?_ ?_ ?_ ?_)
      ((b.short.pull ((access G d n).comp h)).le Slot.fuel)
    · refine (((l.cond (r.left.pull h) (r.right.pull h)).pair
        (l.cond U.here.right.right.left U.here.right.right.right)).use Subtype.val).same ?_
      rintro ⟨s,p⟩
      have z := (a s.i).proceed (t s.i) (nz s.i) _ _ _ p
      dsimp only [id]
      by_cases w : j s.i < mid s <;> simp only [M,w,ite_true,ite_false] <;>
        dsimp only [U,extend,shift,chart,tail] <;> rw [z] <;> rfl
    · refine (U.here.right.left.use Subtype.val).same ?_
      rintro ⟨s,p⟩
      dsimp only [Y,U,extend,shift,chart,tail]
      rw [(a s.i).exit _ _ _ _ _ p,(a s.i).land _ _ _ _ _ _ p]
      rfl
    · rintro ⟨s,p⟩
      dsimp only
      by_cases w : j s.i < mid s <;> simp only [M,w,ite_true,ite_false] <;>
        dsimp only [Y] <;> rw [(a s.i).down (t s.i) (nz s.i) _ _ _ _ p] <;>
        unfold mid at w <;> simp only [w,ite_true,ite_false] <;> rfl
    · intro s;dsimp only [M];split <;> rfl
    · rintro ⟨s,p⟩
      have z : 0 < s.k := (of_decide_eq_true p).1
      dsimp only [M];split <;> change s.k-1 < s.k <;> omega
  have startU : Access U G (start d n) := by
    refine ⟨fun _ => rfl,(beginHere b.depth b.n).env.pair (c.same ?_)⟩
    intro i;rw [Profile.chart,dite_eq_left (nz i)];rfl
  exact ⟨hfast.pull startU,b.sites.name.count _⟩

end Divide

theorem Shifted.value (b : G.Shifted a t) (x : G.Idx j) (m : ∀ i, j i < (a i).n)
    (c : G.Fast (fun i => (a i).chart (t i))) :
    G.Idx (fun i => (a i).value (t i) (j i)) := by
  refine ⟨b.basis.empty.sides ?_ ?_,b.basis.cap.2.mono (fun _ => Profile.value_le ..)⟩
  · refine (b.basis.cap.1.use Subtype.val).same ?_
    intro i;dsimp only; rw [Profile.value,i.property];rfl
  · have h := Access.use G (Subtype.val : {i // (a i).L ≠ []} → I)
    have y := Divide.follow (b.basis.pull h) (fun s => s.property) (x.pull h) (c.pull h)
    have w := (b.pull h).cost (x:=fun s =>
        (a s.val).picked (t s.val) s.property (j s.val) (a s.val).depth 0 (a s.val).n)
      (fun s => ((a s.val).hit _ _ _ (b.fits s.val) (m s.val)).1) y (x.pull h)
    exact ((b.basis.cap.pull h).min w).1.same fun s =>
      congrArg nat ((a s.val).hit _ _ _ (b.fits s.val) (m s.val)).2.symm

end Planar.SCPU.Ctx
