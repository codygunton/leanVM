module

public import ProverX64V3Clmul.Execute.SegRun.Args.Keep
import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `Prediction::args` (x86-64): the cuts' regions are the run's bytes

A walk from a cut is one of the run `c.ρ` if the cut's regions are the run's bytes (`At2.walkA`, `Cut.In`).

- `cut_in`: the base regions by the entry's facts, the windows by hypothesis;
- `in_base`: a cut without windows; `in_arg`: the window of argument `i`; `in_blk`: windows in a block of the function, which is live and not frozen.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable {c : Call} [Host] {k : Nat} {B : Cut2} {g : Nat → BitVec 64} {d : DataMem}

/-- **A cut's regions are the run's**, given its windows. -/
theorem cut_in (he : Entry c) (hr : c.ρ.Acc) {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo)
    (hb : BaseG c g) (hW : ∀ r p, more[r]? = some p → ∀ i < p.2, c.ρ.Rd d (g p.1 + BitVec.ofNat 64 i) ∧
      (7 + r ∉ B.ro → c.ρ.Wr d (g p.1 + BitVec.ofNat 64 i))) : B.In (c.ρ.Rd d) (c.ρ.Wr d) g := by
  intro r b n hbn i hi
  rw [cut_regions hrs hb] at hbn
  by_cases h7 : r < 7
  · rw [List.getElem?_append_left (by rw [baseList_len]; exact h7)] at hbn
    have ro : r ∈ baseRo → c.ρ.Rd d (b + BitVec.ofNat 64 i) → c.ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → c.ρ.Wr d (b + BitVec.ofNat 64 i)) :=
      fun h h' ↦ ⟨h', fun hn ↦ absurd ((hro r h7).mpr h) hn⟩
    match r, h7, hbn with
    | 0, _, hbn =>
      cases hbn
      have h := hr.stk d _ (he.stkE _ (Fr.Ok.frame_scratch (f := c.fr) he.rt (inRange_of_lt _ hi)))
      exact ⟨h.1, fun _ ↦ h.2⟩
    | 1, _, hbn => cases hbn; exact ⟨(he.outE d _ (inRange_of_lt _ hi)).1, fun _ ↦ (he.outE d _ (inRange_of_lt _ hi)).2⟩
    | 2, _, hbn => cases hbn; exact ro (by decide) (he.predE d _ (inRange_of_lt _ hi))
    | 3, _, hbn => cases hbn; exact ro (by decide) (he.tableE d _ (inRange_of_lt _ hi))
    | 4, _, hbn => cases hbn; exact ro (by decide) (he.constsE argsConsts[1] (List.getElem_mem ..) d _ (inRange_of_lt _ hi))
    | 5, _, hbn => cases hbn; exact ro (by decide) (he.constsE argsConsts[2] (List.getElem_mem ..) d _ (inRange_of_lt _ hi))
    | 6, _, hbn => cases hbn; exact ro (by decide) (he.constsE argsConsts[3] (List.getElem_mem ..) d _ (inRange_of_lt _ hi))
  · rw [List.getElem?_append_right (by rw [baseList_len]; omega), baseList_len, List.getElem?_map, Option.map_eq_some_iff] at hbn
    obtain ⟨p, hp, hq⟩ := hbn
    cases hq
    have h := hW (r - 7) p hp i hi
    rwa [show 7 + (r - 7) = r by omega] at h

/-- A cut without windows. -/
theorem in_base (he : Entry c) (hr : c.ρ.Acc) (hrs : B.rs = baseRs) (hro : B.ro = baseRo) (hb : BaseG c g) : B.In (c.ρ.Rd d) (c.ρ.Wr d) g :=
  cut_in he hr (more := []) (hrs.trans (List.append_nil _).symm) (fun _ _ ↦ by rw [hro]) hb fun _ _ h ↦ by simp at h

/-- A cut whose window is argument `i`. -/
theorem in_arg (he : Entry c) (hr : c.ρ.Acc) (hrs : B.rs = baseRs ++ [(26, 48)]) (hro : B.ro = baseRo ++ [7]) (hb : BaseG c g) {i : Nat}
    (h26 : g 26 = argAddr c i) (hi : i < c.nArgs) : B.In (c.ρ.Rd d) (c.ρ.Wr d) g := by
  refine cut_in he hr hrs (fun r h7 ↦ by
    rw [hro, List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.resolve_right (by omega), .inl⟩) hb fun r p hp j hj ↦ ?_
  match r, hp with
  | 0, hp =>
    cases hp
    refine ⟨?_, fun h ↦ absurd (by rw [hro]; decide) h⟩
    show c.ρ.Rd d (g 26 + BitVec.ofNat 64 j)
    have hj : j < 48 := hj
    rw [h26, show argAddr c i = c.ha.ptr + BitVec.ofNat 64 (argBytes * i) from rfl, addr_add]
    exact he.argsE d _ (inRange_of_lt _ (by
      have h1 : argBytes = 48 := rfl
      have h2 : i < c.p.args.length := hi
      rw [h1]
      omega))

/-- **What the function has written at a cut is what the call may write.** -/
theorem at_same (he : Entry c) {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hd : B.dirty = [(0, 0, frameSize)]) {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState} (hA : AtC k c (heap c j) B P g st) :
    SameOutside c.m0.dmem st.data.dmem (CallW c.σ (c.S + argsFrame) c.m0 (InRange c.out 32)) := fun q hq ↦ hA.frame q fun h ↦ hq (by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hF : argsFrame = 224 := rfl
  rcases h with h | h | h | h
  · obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
    rw [hd, List.mem_singleton] at hx
    subst hx
    rw [show ((0, 0, frameSize) : Nat × Nat × Nat).1 = 0 from rfl, region0 hrs hA] at hb
    cases hb
    refine .inr (.inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr ?_))
    simp only [frameSize] at r4 h1 h2
    omega
  · exact h.imp id fun h ↦ .inr (.inr h)
  · refine h.imp id fun h ↦ .inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr ?_)
    have h : InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + argsFrame)) c.S q := h
    rw [inRange_iff (by rw [r3]; omega), r3] at h
    omega
  · exact .inr (.inr (.inr h)))

/-- **A window in a block of the function** is the run's. -/
theorem blk_in (he : Entry c) (hr : c.ρ.Acc) (hs : SameOutside c.m0.dmem d (CallW c.σ (c.S + argsFrame) c.m0 (InRange c.out 32)))
    {σ' : RtState} {bl : List (BitVec 64 × Nat)} {m : MachineData} (hm : m.dmem = d) (hrt : RtNow c σ' bl m) {q : BitVec 64 × Nat} (hq : q ∈ bl)
    {b : BitVec 64} {n : Nat} (hw : Within b n q) : ∀ i < n, c.ρ.Rd d (b + BitVec.ofNat 64 i) ∧ c.ρ.Wr d (b + BitVec.ofNat 64 i) := by
  intro i hi
  subst hm
  have hnw := (hrt.handed q hq).2.1
  have h1 : InRange q.1 q.2 (b + BitVec.ofNat 64 i) := by
    unfold NoWrap at hnw
    obtain ⟨w1, w2⟩ := hw
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  refine hr.live_at he.thaw hs (he.rtE ▸ hrt.at'.1) hrt.at'.2.1 ⟨q, (hrt.live q).mpr (.inl hq), h1⟩ ?_
  exact (hrt.within hq hw i hi).1.imp id fun h ↦ .inr (.inr h)

/-- A cut whose windows are in a block of the function. -/
theorem in_blk (he : Entry c) (hr : c.ρ.Acc) {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hro : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo)
    (hd : B.dirty = [(0, 0, frameSize)]) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : AtC k c (heap c j) B P g st) (hb : BaseG c g) {σ' : RtState} {q : BitVec 64 × Nat} (hrt : RtNow c σ' [q] st.data)
    (hw : ∀ p ∈ more, Within (g p.1) p.2 q) : B.In (c.ρ.Rd st.data.dmem) (c.ρ.Wr st.data.dmem) g :=
  cut_in he hr hrs hro hb fun _ p hp i hi ↦
    have h := blk_in he hr (at_same he hrs hd hA) rfl hrt (List.mem_singleton_self _) (hw p (List.mem_of_getElem? hp)) i hi
    ⟨h.1, fun _ ↦ h.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Args
