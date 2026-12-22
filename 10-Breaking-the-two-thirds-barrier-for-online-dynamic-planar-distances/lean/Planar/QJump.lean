module
public import Planar.QMeeting

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder Planar.QFace
open scoped Classical
variable {V D F : Type} {n f h m : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V} {d e : D} {T : A.Tree}
  {i j k l : Nat}

def acrossEdge (A : Layout V D) (P : D → Int) (d : D) := P d - P (A.rev d)

def jump (A : Layout V D) (P : D → Int) (d : D) := P (A.next d) - P d

theorem edge_anti (ok : A.Valid face) (P : D → Int) : A.Anti (A.acrossEdge P) := by
  intro d
  rw [acrossEdge,acrossEdge,ok.dual]
  omega

theorem rotate_jump (A : Layout V D) (P : D → Int) (d : D) (h : A.rev (A.rev d) = d) :
    P (A.rot d) - P d = A.jump P (A.rev d) - A.acrossEdge P d := by
  rw [jump,next,h,acrossEdge]
  omega

theorem pair_jumps (ok : A.Valid face) (I : Index D h) (P : D → Int) (u : V → Int) :
    pairSum I (A.acrossEdge P) (A.grad u) =
      2*add I.list (fun d => A.jump P d * u (A.End d)) := by
  have one : ∀ d e, A.rev d = A.rev e → d = e :=
    fun d e h => by rw [←ok.dual d,h,ok.dual]
  let r d := P d * A.grad u d
  let t d := P d * u (A.vertex d)
  have h : ∀ d, A.acrossEdge P d * A.grad u d = r d + r (A.rev d) := by
    intro d
    unfold r acrossEdge
    rw [grad_anti ok,Int.sub_mul,Int.mul_neg]; omega
  have j : ∀ d, A.jump P d * u (A.End d) = t (A.next d)-t d+r d := by
    intro d
    have e : A.vertex (A.next d) = A.End d := ok.stars.fixed _
    unfold t r jump grad
    rw [e,Int.sub_mul,Int.mul_sub]; omega
  simp only [pairSum,h,j,add_plus,add_sub,add_rename I one r,add_rename I (I.pre_ok ok.regions).one t]
  omega

def Spokes (A : Layout V D) (P : D → Int) (a b : D) :=
  ∀ d, A.jump P d = light (A.next d = a) - light (A.next d = b)

theorem Spokes.pairing {P : D → Int} {a b : D} (r : A.Spokes P a b) (ok : A.Valid face)
    (I : Index D h) (u : V → Int) :
    pairSum I (A.acrossEdge P) (A.grad u) = 2*(u (A.vertex a) - u (A.vertex b)) := by
  rw [pair_jumps ok]
  have unit (a : D) :
      add I.list (fun d => light (A.next d = a) * u (A.End d)) = u (A.vertex a) := by
    let t d := if d = a then u (A.vertex d) else 0
    have e : add I.list t = u (A.vertex a) := sum_point I.list I.unique (I.all a) _
    rw [←e,←add_rename I (I.pre_ok ok.regions).one t]
    apply sum_ext
    intro d _
    have same : A.vertex (A.next d) = A.End d := ok.stars.fixed _
    by_cases h : A.next d = a
    · simp only [t,light,ite_eq_left h,Int.one_mul,same]
    · simp [t,light,h]
  simp only [r _,Int.sub_mul,add_sub,unit]

theorem offset_last (o : Orbits A.next face)
    {c u : D} (h : face c = face u) (last : A.next d = c) :
    offset A.next c u ≤ offset A.next c d := by
  have p := (o.iff _ _).mp h
  have q : Along A.next c d := (o.iff _ _).mp ((congrArg face last).symm.trans (o.fixed d))
  apply Nat.le_of_not_gt
  intro k
  have v : visit A.next c (offset A.next c d + 1) = c := by
    rw [visit,(offset_ok q).1,last]
  exact offset_ne p (Nat.zero_lt_succ _) k v.symm

namespace Listing
variable (L : A.Listing face m)

def InsideGap (i j : Nat) (d : D) := L.number i ≤ offset A.next L.first d ∧
  offset A.next L.first d < L.number j

noncomputable def gap (i j : Nat) (d : D) := light (L.InsideGap i j d)

theorem gap_valid (t : Nat) (u : Nat) (d : D) : L.gap t u d = 0 ∨ L.gap t u d = 1 := by
  unfold gap light
  split <;> omega

theorem gap_between (p : i ≤ k) (q : k < j) (r : j < m) : L.gap i j (L.atD k) = 1 := by
  have e : L.number i ≤ L.number k := by
    rcases Nat.eq_or_lt_of_le p with rfl|lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (L.strict lt (by omega))
  exact ite_eq_left ⟨e,L.strict q r⟩

theorem gap_step (G : A.Sphere face n h f) (p : i < j) (q : j < m)
    (z : face L.first = face d) :
    A.jump (L.gap i j) d = light (A.next d = L.atD i) - light (A.next d = L.atD j) := by
  have nt : Along A.next L.first (A.next d) := .more ((G.regions.iff _ _).mp z)
  have same (l) (u : l < m) : A.next d = L.atD l ↔ offset A.next L.first (A.next d) = L.number l :=
    ⟨fun h => congrArg (offset A.next L.first) h,offset_inj nt (L.along G.toValid u)⟩
  have le := L.strict p q
  unfold jump gap InsideGap
  rw [propext (same i (by omega)),propext (same j q)]
  by_cases t : A.next d = L.first
  · have k : L.number j ≤ offset A.next L.first d := offset_last G.regions (L.same j q) t
    rw [t,offset_start]
    unfold light
    split <;> split <;> split <;> split <;> omega
  · rw [offset_next G.darts G.regions z t]
    unfold light
    split <;> split <;> split <;> split <;> omega

end Listing
end Planar.QCircuit.Layout
