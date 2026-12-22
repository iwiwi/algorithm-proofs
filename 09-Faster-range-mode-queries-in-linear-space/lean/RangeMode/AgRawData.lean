module

public import RangeMode.AgRouteTable

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {u : I → Tint.Family}
  {x : I → Tint.Raw} {j k d : I → Nat} {hi : ∀ i, j i<(a i).u}

theorem StripPlan.family (h : StripPlan e a A j hi) (left : Bool) (hd : Know e d) :
    FamilyPlan e a j (fun i => ((a i).strip (j i) (hi i)).family
      ((a i).common.P (A i)) left (d i)) :=
  ⟨h.toScalars,h.levelNo,hi,
    fun hf hk hu => ((h.pull hf).route left (hd.pull hf) hk hu).safe,
    fun hf hk hu => ⟨(h.pull hf).cards left left hk hu,
      (h.pull hf).cards left (!left) hk hu⟩,
    fun hf hk hu => (h.pull hf).filter left hk hu⟩

structure RawData (e : Env I) (a : I → Band.Params) (x : I → Tint.Raw) : Prop where
  left : CardData e a (fun i => ⟨(x i).S,(x i).X⟩)
  right : CardData e a (fun i => ⟨(x i).T,(x i).Y⟩)
  third : Scans e a (fun i => (a i).bins.span) (fun i => (x i).F) 3
  shift : Know e (fun i => (x i).c)
  limit : ∀ i, (x i).c≤(a i).N

theorem RawData.pull (h : RawData e a x) (hf : Refines e g f) :
    RawData g (fun i => a (f i)) (fun i => x (f i)) :=
  ⟨h.left.pull hf,h.right.pull hf,h.third.pull hf,h.shift.pull hf,fun _ => h.limit _⟩

theorem FamilyPlan.raw (h : FamilyPlan e a j u) (r : Routes e a u)
    (hk : Know e k) (hu : ∀ i, k i<issueCount (a i)) :
    RawData e a (fun i => (u i).raw (k i)) := by
  have hs := h.safe (Refines.refl e) hk hu
  have hf := r.field h.toScalars hk hu
  have ha : Know e (fun i => ((u i).route (k i)).first) := hf 0 (by decide)
  have hb : Know e (fun i => ((u i).route (k i)).other) := hf 1 (by decide)
  have hc : Know e (fun i => ((u i).route (k i)).third) := hf 2 (by decide)
  exact ⟨(h.get (Refines.refl e) ha (fun i => (hs i).first)).1,
    (h.get (Refines.refl e) hb (fun i => (hs i).other)).2,
    (h.filter (Refines.refl e) hc (fun i => (hs i).third)).marks,
    hf 3 (by decide),fun i => (hs i).shift⟩

theorem RawData.spurious (h : RawData e a x) (hk : Know e k) (hd : Know e d) :
    Flag e (fun i => (x i).falseAt (d i) (k i)) := by
  have hx := h.left.value.atKey hk
  have hy := h.right.value.atKey hk
  have p := h.left
  have hz := hy.add h.shift (p.broad (fun i => by
    have := h.right.bounded i (k i); have := h.limit i; omega))
  exact ((Flag.eq p.room (hz.mod hd) (hx.mod hd)).and
    ((Flag.eq p.room hz hx).neg p.room)).congr
      (fun _ => by simp [Tint.Raw.falseAt,Deep.spurious])

end RangeMode.AG
