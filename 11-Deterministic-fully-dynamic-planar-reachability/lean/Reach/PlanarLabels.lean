module
public import Reach.LinkedLabels

@[expose] public section

/-! Unconditional terminal labels on arbitrary planar directed graphs, including disconnected and empty inputs. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v x0 y0 : V} {P : PredV V}

theorem plain_within (G : Rel V) (P : PredV V) :
    plain (onSet G P) = onSet (plain G) P := by
  funext x y; apply propext
  simp only [plain,onSet]
  grind

def partOf (G : Rel V) (u : V) := Path (plain G) u

theorem part_eq (p : partOf G u v) : partOf G u = partOf G v := by
  funext x; apply propext
  exact ⟨fun h => ((plain_sym G).rev p).trans h,fun h => p.trans h⟩

theorem linked_part (G : Rel V) (u : V) : linked (plain (onSet G (partOf G u))) := by
  rw [plain_within]
  apply region_linked
  have m (x) (h : partOf G u x) : Within (plain G) (partOf G u) u x := by
    induction h with
    | nil => exact .nil
    | step p e ih => exact ih.step ⟨p,p.step e,e⟩
  exact fun _ _ a b => (((plain_sym G).on _).rev (m _ a)).trans (m _ b)

theorem part_path (p : Path G u v) : Path (onSet G (partOf G u)) u v := by
  induction p with
  | nil => exact .nil
  | step p e ih => exact ih.step ⟨weakness p,weakness (p.step e),e⟩

theorem part_live (h : endAt (plain (onSet G (partOf G u))) v) : partOf G u v := by
  rw [plain_within] at h
  exact h.choose_spec.1

variable [Listed V] {A : PredV V} {k : Nat}

theorem planar_labels (a : allowed (plain G)) (h : size A < 2^k) :
    ∃ L, Labeled G A k L := by
  have get (x) : ∃ L, Labeled (onSet G (partOf G x)) A k L := by
    apply linked_labels (linked_part G x) _ h
    rw [plain_within]
    exact a.sub (fun _ _ h => h.2.2)
  let M := fun P => open Classical in
    if t : ∃ L, Labeled (onSet G P) A k L then Classical.choose t else fun _ => []
  have ok (x) : Labeled (onSet G (partOf G x)) A k (M (partOf G x)) := by
    rw [show M (partOf G x) = Classical.choose (get x) from dite_eq_left (get x)]
    exact Classical.choose_spec (get x)
  refine ⟨fun x => M (partOf G x) x,fun x => (ok x).short x,
    fun x => (ok x).bounded x,?_,?_,?_⟩
  · intro x t b
    have j := (ok x).live x t b
    rw [plain_within] at j
    exact ⟨_,j.choose_spec.2.2⟩
  · intro x y b
    have e : partOf G x = partOf G y := by
      obtain ⟨t,m,q,l,f⟩ := b
      have u := part_live ((ok x).live _ _ m)
      have v := part_live ((ok y).live _ _ l)
      exact (part_eq u).trans ((congrArg (partOf G) f.1).trans (part_eq v).symm)
    rw [e] at b
    exact walk_forget ((ok y).sound _ _ b)
  intro x y m n p
  rw [←part_eq (G:=G) (weakness p)]
  exact (ok x).cover _ _ m n (part_path p)

theorem labels_from_input {n : Nat} {D : Model.Graph n} (a : Model.planar D)
    (A : PredV (Fin n)) :
    ∃ L, Labeled D A ((size A).log2+1) L :=
  planar_labels (ground_allowed a) (Nat.lt_log2_self)

end Reach.Paths
