module

public import ProverX64V3Clmul.Execute.SegRun.Own.Glue
public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Prediction::own` (x86-64) under a run: the bytes that it takes

`On ρ c`: the call `c` in the run `ρ` (`RunCfg`): its stack, what it reads and what it writes are the run's bytes, and nothing that it may write is frozen.

- `On.malloc`, `On.free`, `On.onStk`: the C library's contracts at the call's runtime;
- `cut_same`, `leaf_same`: from the entry to a cut or a leaf, memory changed only where the call may write (`CallW`);
- `On.unfrozen`, `On.window`: a window of the function's blocks is the run's to read and to write;
- `On.cut`, `On.cut0`: the regions of a cut are the run's (`Cut.In`), the base ones from the ghosts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk (Reads Owns)
open ProverX64V3Clmul.KeccakGkr (scratch_iff)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable {A : Type}

/-- The run `ρ`, which may also stop at any allocation failure: what `RunCfg.Ok` asks of a run. -/
abbrev orAlloc [Kraken.Labels] (ρ : RunCfg) : RunCfg := { ρ with Stp := fun st ↦ ρ.Stp st ∨ AtAllocFailure st }

/-- **The call `c` in the run `ρ`** (see the module's docstring). -/
structure On [Host] (ρ : RunCfg) (c : Call A) : Prop where
  ok : (orAlloc ρ).Ok
  /-- The function stops only at a failed allocation, not at a capacity overflow. -/
  abort : ∀ st, AllocAbort st → ρ.Stp st
  rt : c.rt = ρ.rt
  budget : c.rt.budget ≤ c.S
  stk : ρ.OnStk (c.S + ownFrame) c.m0
  out : Owns ρ (InRange c.out 16)
  pred : Reads ρ (InRange c.pr predBytes)
  curs : Reads ρ (InRange c.hc.ptr (8 * c.p.at2.cursors.length))
  dcur : Reads ρ (InRange c.hd.ptr (8 * c.p.dcur.length))
  low : Reads ρ (InRange (addrOf ownLowLabel) 4)
  thaw : Thaw ρ c.σ (c.S + ownFrame) c.m0 (InRange c.out 16)

/-- Memory `d` is the entry's but where the call may write: the runtime's bytes, its stack, the result, bytes not mapped at the entry. -/
abbrev Same (c : Call A) (d : MachineData) : Prop := SameOutside c.m0.dmem d.dmem (CallW c.σ (c.S + ownFrame) c.m0 (InRange c.out 16))

end

public section

variable {A : Type} {c : Call A}

/-! ## The writes since the entry -/

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- **The writes to the frame and the result** of a cut's environment `E`: on the function's
stack, or the result. -/
theorem inLim_res {E : Env} (h0 : E.regions[0]? = some (c.base, frameSize + 8))
    (h1 : E.regions[1]? = some (c.out, 16)) {L : List (Nat × Nat × Nat)}
    (hL : ∀ q ∈ L, q = (0, 0, frameSize) ∨ q = (1, 0, 16)) {a : BitVec 64} (h : InLim E L a) :
    scratch c.m0 (c.S + ownFrame) a ∨ InRange c.out 16 a := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  rcases hL q hq with rfl | rfl
  · rw [h0] at hb
    cases hb
    refine .inl ((scratch_iff (by omega)).mpr ?_)
    simp only [frameSize] at r4 ha1 ha2 ⊢
    have : ownFrame = 128 := rfl
    omega
  · rw [h1] at hb
    cases hb
    have hnw := he.outNoWrap
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using ha1, by simpa using ha2⟩)

omit he [Kraken.Labels] in
/-- Memory changed only in `R` (the frame and the result), in heapish bytes, in outer memory or where the entry had no data memory. -/
theorem same_of {d : MachineData} {R : BitVec 64 → Prop} (hR : ∀ a, R a → scratch c.m0 (c.S + ownFrame) a ∨ InRange c.out 16 a)
    (hs : SameOutside c.m0.dmem d.dmem (fun a => R a ∨ Heapish c a ∨ Out c a ∨ Unm c.m0 a)) : Same c d := fun p hp => hs p fun h => hp <| by
  rcases h with h | h | h | h
  · exact .inr ((hR p h).imp_right .inl)
  · exact h.elim .inl fun h => .inr (.inr (.inr h))
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      change InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + ownFrame)) c.S p at h
      unfold scratch
      unfold InRange at h ⊢
      omega
  · exact .inr (.inr (.inr h))

end

section
variable [Host] {k : Nat} (he : Entry c)
include he

/-- **From the entry to a cut**, whose dirty ranges are the frame and the result. -/
theorem cut_same {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) B P g st c.fr.rel) (hL : ∀ q ∈ B.dirty, q = (0, 0, frameSize) ∨ q = (1, 0, 16)) :
    Same c st.data := same_of (fun _ h => inLim_res he (region0 hrs hA) (region1 hrs hA) hL h) hA.frame

/-- **From the entry to a leaf** that writes in the frame and the result. -/
theorem leaf_same {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) B P g st c.fr.rel) (hL : ∀ q ∈ B.dirty, q = (0, 0, frameSize) ∨ q = (1, 0, 16))
    {S : SState} {d' : MachineData} (hm : Match (B.envAt k g st.data) S d') {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ q = (1, 0, 16)) : Same c d' :=
  ((cut_same he hrs hA hL).trans (hm.sameOutside_within hA.wf hW)).mono fun _ h => h.elim id fun h =>
    .inr ((inLim_res he (region0 hrs hA) (region1 hrs hA) hl h).imp_right .inl)

end

namespace On

variable [Host] {ρ : RunCfg}

/-! ## The callees -/

theorem malloc (hρ : On ρ c) (σ : RtState) : SpecR ρ.tr (Kraken.label! "malloc")
    (fun m ↦ (RtPre c.rt c.S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) ∧ ρ.OnStk c.S m)
    (fun m m' ↦ (∃ σ', Allocated c.rt c.S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb ⊢
  exact hρ.ok.malloc _ hb σ

theorem free (hρ : On ρ c) (σ : RtState) (n : Nat) : SpecR ρ.tr (Kraken.label! "free")
    (fun m ↦ (RtPre c.rt c.S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n, ¬ scratchRet m c.S (reg m .rdi + BitVec.ofNat 64 i)) ∧ CallRule m ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ ρ.Frozen m.dmem q) ∧ ρ.OnStk c.S m) (fun m m' ↦ FreePost c.rt c.S σ n m m' ∧ m'.df = false) := by
  have hb := hρ.budget
  rw [hρ.rt] at hb ⊢
  exact hρ.ok.free _ hb σ n

/-- A callee's stack, from RSP at the frame's base. -/
theorem onStk (hρ : On ρ c) (he : Entry c) {d : MachineData} (hd : rspOf d = c.base) : ρ.OnStk c.S d := fun q hq ↦
  hρ.stk q (he.scratch_sub hd hq)

/-! ## The function's blocks -/

/-- **No byte of the function's blocks is frozen.** -/
theorem unfrozen (hρ : On ρ c) {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData} (hs : Same c d) (hrt : RtNow c σ' bl d)
    {q : BitVec 64 × Nat} (hq : q ∈ bl) {a : BitVec 64} (h : InRange q.1 q.2 a) : ¬ ρ.Frozen d.dmem a := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr h
  exact hρ.thaw _ hs _ ((hrt.heapish hq i hi).elim .inl fun h ↦ .inr (.inr (.inr h)))

/-- **A window of the function's blocks is the run's.** -/
theorem window (hρ : On ρ c) {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData} (hs : Same c d) (hrt : RtNow c σ' bl d)
    {q : BitVec 64 × Nat} (hq : q ∈ bl) {b : BitVec 64} {n : Nat} (hw : Within b n q) :
    ∀ i < n, ρ.Rd d.dmem (b + BitVec.ofNat 64 i) ∧ ρ.Wr d.dmem (b + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hnw := (hrt.handed q hq).2.1
  have hin : InRange q.1 q.2 (b + BitVec.ofNat 64 i) := by
    unfold NoWrap at hnw
    unfold Within at hw
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  exact (hρ.ok.live σ' _ (hρ.rt ▸ hrt.at'.1) hrt.at'.2.1 _ ⟨q, (hrt.live q).mpr (.inl hq), hin⟩).imp_right fun h ↦ h (hρ.unfrozen hs hrt hq hin)

/-! ## The cuts -/

variable {k : Nat}

/-- **The regions of a cut are the run's**: the base ones from the ghosts, the others by `hmore`. -/
theorem cut (hρ : On ρ c) (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more) (hlab : B.labels = baseLabels)
    (hro : ∀ r ∈ baseRo, r ∈ B.ro) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel)
    (hmore : ∀ r, 6 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → ∀ i < n,
      ρ.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  obtain ⟨h17, h5, h4, h18, h19, h20⟩ := cut_ghosts hrs hlab hA
  intro r b n hb i hi
  by_cases h6 : 6 ≤ r
  · exact hmore r h6 b n hb i hi
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb'
  have got : ∀ {l : Label}, l ∈ runtimeSyms → l ≠ "__tls_get_addr" → ∀ j < 8, ρ.Rd st.data.dmem (gotAddr l + BitVec.ofNat 64 j) :=
    fun hl hne j hj ↦ hρ.ok.got _ _ hl hne _ (inRange_of_lt _ hj)
  have ro : r ∈ baseRo → r ∉ B.ro → ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i) := fun h h' ↦ absurd (hro r h) h'
  match r, hb', ro with
  | 0, hb', _ =>
    cases hb'
    rw [h17]
    exact (hρ.ok.stk _ _ (hρ.stk _ (Fr.Ok.frame_scratch (f := c.fr) he.rt (inRange_of_lt _ hi)))).imp_right fun h _ ↦ h
  | 1, hb', _ => cases hb'; rw [h5]; exact (hρ.out _ _ (inRange_of_lt _ hi)).imp_right fun h _ ↦ h
  | 2, hb', ro => cases hb'; exact ⟨by rw [h4]; exact hρ.pred _ _ (inRange_of_lt _ hi), ro (by decide)⟩
  | 3, hb', ro => cases hb'; exact ⟨by rw [h18]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 4, hb', ro => cases hb'; exact ⟨by rw [h19]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 5, hb', ro => cases hb'; exact ⟨by rw [h20]; exact hρ.low _ _ (inRange_of_lt _ hi), ro (by decide)⟩
  | r + 6, _, _ => exact absurd (Nat.le_add_left 6 r) h6

/-- **The regions of a cut without a window are the run's.** -/
theorem cut0 (hρ : On ρ c) (he : Entry c) {B : Cut2} (hrs : B.rs = baseRs ++ []) (hlab : B.labels = baseLabels)
    (hro : ∀ r ∈ baseRo, r ∈ B.ro) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
  hρ.cut he hrs hlab hro hA fun r h6 b n hb ↦ by
    have := regions_lt (B := B.toCut) (g' := g) hb
    rw [hrs] at this
    exact absurd this (Nat.not_lt.mpr h6)

end On

end

end ProverX64V3Clmul.Execute.SegRun.Own
