module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Post
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Runtime.WriteSafe

/-!
# `Plan::new::{closure#0}` (x86-64): reads and frame-only leaves

- `same_m0`: a byte off the stack, off the slots, none of the runtime's and data memory at the entry
  is the entry's at every cut whose dirty range is the frame;
- `eval_load8`, `ofNat_word`: a cut's 8-byte load is the word in memory;
- `frame_lim`: a write of a leaf's frame range is in the frame and data memory;
- `Done.leaf`: the state across tasks after a leaf that writes only the frame.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

public section

theorem ofNat_word {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    BitVec.ofNat 64 (wordOf d a 8) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem eval_load8 [Kraken.Labels] {E : Env} {r off : Nat} :
    (Sym.load r off 8).eval E = BitVec.ofNat 64 (wordOf E.mem0 (E.base r + BitVec.ofNat 64 off) 8) :=
  ProverX64V3Clmul.Pool.load_eq_wordOf E r off

section
variable [Host] {k : Nat} {c : CC}

/-- Region 0 of a cut past the entry: the frame. -/
theorem region0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hbg : BaseG c g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [cut_regions hrs hbg]; rfl

/-- **A write in a leaf's frame range** is a byte of the frame, data memory. -/
theorem frame_lim {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st)
    (hbg : BaseG c g) {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q = (0, 0, frameSize))
    {a : BitVec 64} (ha : InLim (B.envAt k g st.data) lim a) :
    InRange c.base (frameSize + 8) a ∧ (st.data.dmem.get? a).isSome := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  rw [hl q hq] at h1 h2 hb
  rw [region0 hrs hbg, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw := hA.wf.noWrap 0 c.base (frameSize + 8) (region0 hrs hbg)
  dsimp only at h1 h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := frameSize + 8) (by omega) (by omega)
  exact ⟨inRange_add hi (by decide), hA.wf.mapped 0 c.base (frameSize + 8) (region0 hrs hbg) i hi⟩

/-- **A byte off the stack, off the slots, none of the runtime's and data memory at the entry is the
entry's** at a cut whose dirty range is the frame. -/
theorem same_m0 (he : c.Entry) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hdA : A.dirty = dirtyRs) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) (heap c j) A P g st) (hbg : BaseG c g)
    {q : BitVec 64} (hns : ¬ scratchRet c.m0 (c.S + frameSize) q) (hsl : ¬ c.Slots q)
    (hno : ¬ c.σ.own q) (hmap : (c.m0.dmem.get? q).isSome) :
    st.data.dmem.get? q = c.m0.dmem.get? q := by
  refine hA.frame q fun h => ?_
  rcases h with h | (h | h) | h | h
  · rw [hdA] at h
    exact hns (frame_stack he (frame_lim hrs hA hbg (fun q hq => by simpa [dirtyRs] using hq) h).1)
  · rcases h with h | h | h
    · exact hno h
    · change (c.m0.dmem.get? q).isNone at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · exact not_inBlocks_nil h
  · exact hsl h
  · rcases h with h | h | h
    · exact hno h
    · exact hns (by unfold scratchRet; unfold InRange at h ⊢; simp only [CC.call] at h; omega)
    · exact not_inBlocks_nil h
  · change (c.m0.dmem.get? q).isNone at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap

/-- **A word the closure reads is the entry's** at a cut whose dirty range is the frame. -/
theorem word_now (he : c.Entry) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hdA : A.dirty = dirtyRs) {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Kit.Out c.call) (heap c j) A P g st) (hbg : BaseG c g)
    {w : BitVec 64 × Nat} (hw : w ∈ c.e.words) : WordAt st.data.dmem w.1 8 w.2 := by
  have hp := CC.pre he
  have hwa := (hp.words w hw).1
  refine hwa.of_agree fun i hi => ?_
  have hin : ∃ w' ∈ c.e.words, InRange w'.1 8 (w.1 + BitVec.ofNat 64 i) :=
    ⟨w, hw, inRange_add hi (by decide)⟩
  have ha := hp.apart _ (.inr (.inr hin))
  exact same_m0 he hrs hdA hA hbg ha.2.1
    (fun hs => (hp.apart _ (.inl hs)).2.2 hs |>.2 hin) ha.1 (hwa.1 i hi)

/-- **The state across tasks after a leaf** that writes only the frame. -/
theorem Done.leaf (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Kit.Out c.call) H B P g st)
    (hbg : BaseG c g) {t : Nat} (ht : t ≤ c.stop) {σ' : RtState} {hs : Nat → PartHdr}
    {cur : List Region} (hd : Done c st.data t σ' hs cur) {S : SState} {d' : MachineData}
    (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true) (hl : ∀ q ∈ lim, q = (0, 0, frameSize)) :
    Done c d' t σ' hs cur :=
  Done.frame he ht hd (RtNow.leafC he hrs hA hbg hd.rt hm hW fun q hq => .inl (hl q hq))
    (hm.sameOutside_within hA.wf hW) fun _ ha => frame_lim hrs hA hbg hl ha

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
