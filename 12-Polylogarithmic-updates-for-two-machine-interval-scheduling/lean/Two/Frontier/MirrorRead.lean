module
public import Two.Frontier.MirrorPut

@[expose] public section
namespace Two.Machine
open Keys Cell

variable {δ : Nat} {I : Type} {D : Context I} {P z y b : I → Int}
  {s : I → Keys} {f : I → Int → Int}

def reflectedValue (p : Period δ D P)
    (c : ∀ i, Circle (P i) (f i)) (len : Short D (fun i => f i 0))
    (a : Fast δ D (fun i => mirror (P i) (s i) (f i))) (x : Word δ D z)
    (hit : ∀ i, repeats (P i) (reflects (P i) (s i) (f i)) (z i)) :
    Word δ D (fun i => f i (-z i)) := by
  have v : Stored δ D (fun i => reflects (P i) (s i) (f i))
      (fun i u => num (flipLine (f i) u)) := a
  have k := x.mod p.read
  have sh : Short D (fun i => flipLine (f i) (z i % P i)) := by
    have r := (Short.int D 0).sub len
    apply ((k.small.add r).sub p.read.small).inside ((k.small.add r).add p.read.small)
    all_goals
      intro i
      have u := (c i).flip.range (p.pos i) (z i % P i)
      rw [show flipLine (f i) 0 = -f i 0 by simp [flipLine]] at u
      omega
  have y : Word δ D (fun i => flipLine (f i) (z i % P i)) := ⟨v.value k hit,sh⟩
  apply ((k.sub x).sub y).eq
  intro i
  have h := (c i).flip.same (Int.emod_emod (z i) (P i))
  rw [show flipLine (f i) (z i) = -f i (-z i) from rfl] at h
  omega

def readFloor (p : Period δ D P)
    (c : ∀ i, Circle (P i) (f i)) (len : Short D (fun i => f i 0))
    (a : Fast δ D (fun i => mirror (P i) (s i) (f i)))
    (x : Word δ D y) (u : Word δ D b) :
    Word δ D (fun i => floorSample (P i) (s i) (f i) (y i) (b i)) := by
  have v : Stored δ D (fun i => reflects (P i) (s i) (f i))
      (fun i u => num (flipLine (f i) u)) := a
  let z := fun i => (reflects (P i) (s i) (f i)).ceil (P i) (-y i)
  apply (v.ceil p.read x.negative).bind (Nat.le_refl _)
  intro w
  have k := Access.plus D (fun i => num (z i))
  apply (w.lt ((x.negative.add p.read).atCtx k)).casesWord
  · intro J E e r h
    have t := k.comp r
    have l := reflectedValue (p.atCtx t) (fun _ => c _) (len.atCtx t) (a.atCtx t)
      (w.atCtx r) (fun i => (ceil_spec (p.pos _) _ _).hit (h i))
    exact ((u.atCtx t).max l).eq fun i => (ite_eq_left (h i)).symm
  intro J E e r h
  exact (u.atCtx (k.comp r)).eq fun i => (ite_eq_right (h i)).symm

end Two.Machine
