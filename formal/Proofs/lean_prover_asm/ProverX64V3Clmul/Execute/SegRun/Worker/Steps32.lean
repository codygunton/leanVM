module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps31

/-!
# The segment worker (x86-64): the out's copies (nodes 32, 34, 37, 38)

Each step is a `memcpy` within the frame (`copy_call`), the out at frame 888 growing by the walk's
objects:

- `mc1_step` (32): the segment (frame 224, 272 bytes) to frame 1176;
- `someO_step` (34): `Some(out)`'s rest (frame 896, 576 bytes) to frame 1472, its first word to
  ghost 164;
- `errO_step` (37), `mcE1_step` (38): an error's or `Ok(false)`'s run and segment, as 32 and 31.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-- **The out's image grows by a copy**: its bytes `[lo, mid)` kept, `[mid, hi)` copied from frame
`s` where `d` holds the walk's objects' bytes from `mid`. -/
theorem Img.grow {c : Call T} {d d' dw : DataMem} {lo mid hi s : Nat} (h : Img c d dw c.outF lo mid)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ i, lo ≤ i → i < mid → ¬W (c.outF + BitVec.ofNat 64 i))
    (hcop : ProverAsm.Witness.X64.Tramp.Copied d d' (c.fb (888 + mid)) (c.fb s) (hi - mid))
    (hsrc : ∀ i, mid ≤ i → i < hi → d.get? (c.fb (s + (i - mid))) = dw.get? (c.src i)) :
    Img c d' dw c.outF lo hi := fun i h1 h2 ↦ by
  by_cases hm : i < mid
  · exact (hs _ (hW i h1 hm)).trans (h i h1 hm)
  · have e : c.outF + BitVec.ofNat 64 i = c.fb (888 + mid) + BitVec.ofNat 64 (i - mid) := by
      have e2 : 888 + i = 888 + mid + (i - mid) := by omega
      rw [addr_add, addr_add, e2]
    rw [e, hcop (i - mid) (by omega), addr_add]
    exact hsrc i (by omega) h2

/-- Equal bytes, equal words. -/
theorem wordOf_congr {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a' + BitVec.ofNat 64 i)) :
    wordOf d a n = wordOf d' a' n := by
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (by simpa using hi)]

/-- A byte of the out at frame 888, `i < 584`, is the frame's byte `888 + i`. -/
theorem outF_eq {c : Call T} (i : Nat) : c.outF + BitVec.ofNat 64 i = c.fb (888 + i) :=
  addr_add _ _ _

section
variable [Kraken.Labels] {c : Call T}

/-- The walk's objects in the frame are off a copy to frame `t ≥ 784`. -/
theorem src_not_copy (he : c.Entry) {d : MachineData} {t n : Nat} (ht : t + n ≤ frameSize)
    (ht' : 784 ≤ t) {i : Nat} (hi : i < outBytes) : ¬CopyW c d t n (c.src i) := by
  rw [c.src_eq]
  have := srcOff_lt hi
  exact CopyW.not_fb he ht (by omega) (by simp only [frameSize]; omega) (by omega)

/-- The out's bytes `[0, mid)` are off a copy to frame `888 + mid`. -/
theorem out_not_copy (he : c.Entry) {d : MachineData} {mid n : Nat}
    (ht : 888 + mid + n ≤ frameSize) {i : Nat} (hi : i < mid) :
    ¬CopyW c d (888 + mid) n (c.outF + BitVec.ofNat 64 i) := by
  rw [outF_eq]
  exact CopyW.not_fb he ht (by omega) (by simp only [frameSize] at ht ⊢; omega) (by omega)

end

/-! ## The steps -/

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The segment copied out** (`mc1`, node 32): to `mc2`. -/
theorem mc1_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 32) mc1 (Pmc1 c) g st) : Goal k ρ c 32 g st := by
  obtain ⟨-, -, -, ok3, -⟩ := ok_outs
  obtain ⟨-, -, -, -, r0, r1, r2, r3, -⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, dw, hout, hpost, rfl, hab, himg⟩ := hA.p
  set E := mc1.envAt k g st.data with hE
  rw [show memcpyLim 464 = [(0, 888 + 288, 888 + 288 + 272)] from rfl] at ok3
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wMc1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_call (A := mc1) (B := mc2) (j' := 33) (P' := Pmc2 c) (t := 888 + 288) (s := 224)
    (n := 272) he hρ hA rfl rfl rfl rfl rfl hm hpc ok3 r0 r1 r2 r3 (by decide) (by decide)
    (by decide) (by decide) (by decide) hout.seg (hout.seg.gh.keep fun _ _ ↦ rfl) hpost.n
    hpost.nlt fun st2 hk hs hcop hdf2 ↦ ?_).monoR fun st2 h ↦ .inr ⟨33, _, h,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩
  exact ⟨cc, cb, .ok (true, y), y, bo, dw,
    hout.frame he (fun b hb ↦ List.mem_append_left _ (by simpa using hb)) hk hs (fun q h ↦ h.frame he (by decide))
      (fun i hi ↦ src_not_copy he (by decide) (by decide) hi) hdf2 (fun _ _ ↦ rfl) hout.walked.res,
    hpost, rfl, hab,
    himg.grow hs (fun i _ hi ↦ out_not_copy he (by decide) hi) (by simpa using hcop)
      fun i h1 h2 ↦ by
        rw [← hout.src i (by unfold outBytes; omega), c.src_eq]
        simp only [srcOff, show ¬i < 288 by omega, show i < 560 by omega, ↓reduceIte]⟩

/-- **`Some(out)`'s rest copied** (`someO`, node 34): its first word to ghost 164, to `mc3`. -/
theorem someO_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 34) someO (PsomeO c) g st) : Goal k ρ c 34 g st := by
  obtain ⟨-, -, -, -, -, -, ok6, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, r0, r1, r2, r3, -⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, dw, hout, hpost, rfl, hab, himg⟩ := hA.p
  set E := someO.envAt k g st.data with hE
  rw [show memcpyLim 520 = [(0, 1472, 1472 + 576)] from rfl] at ok6
  have h0 := region0 (B := someO) rfl hA
  have hgC : ∀ d j, j ≠ 164 → gC [(164, .load 0 888 8)] [] [] E d j = g j := fun d j hj ↦ by
    show gOf _ E j = _
    rw [gOf_none (by simp [hj])]; rfl
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wSomeO ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_call (A := someO) (B := mc3) (j' := 35) (P' := Pmc3 c) (t := 1472) (s := 896)
    (n := 576) he hρ hA rfl rfl rfl rfl rfl hm hpc ok6 r0 r1 r2 r3 (by decide) (by decide)
    (by decide) (by decide) (by decide) hout.seg
    (hout.seg.gh.keep fun j hj ↦ hgC _ j (by rintro rfl; exact absurd hj (by decide)))
    ((hgC _ 39 (by decide)).trans hpost.n) hpost.nlt fun st2 hk hs hcop hdf2 ↦ ?_).monoR
      fun st2 h ↦ .inr ⟨35, _, h,
        μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hgC _ 26 (by decide))⟩
  refine ⟨cc, cb, .ok (true, y), y, bo, dw,
    hout.frame he (fun b hb ↦ List.mem_append_left _ (by simpa using hb)) hk hs (fun q h ↦ h.frame he (by decide))
      (fun i hi ↦ src_not_copy he (by decide) (by decide) hi) hdf2
      (fun j hj ↦ hgC _ j (by rintro rfl; exact absurd hj (by decide)))
      (hout.walked.res.keep fun j h1 h2 ↦ hgC _ j (by omega)),
    hpost.keep (hgC _ 39 (by decide)) (hgC _ 41 (by decide)) (hgC _ 42 (by decide)), rfl, hab,
    fun i h1 h2 ↦ ?_, ?_⟩
  · have e : c.fr.base + 1464#64 + BitVec.ofNat 64 i = c.fb 1472 + BitVec.ofNat 64 (i - 8) := by
      show c.fr.base + BitVec.ofNat 64 1464 + _ = _
      rw [addr_add, addr_add]; congr 2; omega
    rw [e, hcop (i - 8) (by omega), addr_add, show 896 + (i - 8) = 888 + i by omega, ← addr_add]
    exact himg i (by omega) h2
  · show (Sym.load 0 888 8).eval E = _
    simp only [Sym.eval]
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq h0]
    congr 1
    refine wordOf_congr fun i hi ↦ ?_
    show st.data.dmem.get? _ = _
    have := himg i (Nat.zero_le _) (by omega)
    rw [show c.fr.base + BitVec.ofNat 64 888 = c.outF from rfl, this, c.src_eq,
      show c.runF + BitVec.ofNat 64 i = c.fb (496 + i) from addr_add _ _ _]
    simp only [srcOff, show i < 288 by omega, ↓reduceIte]

/-- **An error's or `Ok(false)`'s run copied out** (`errO`, node 37): to `mcE1`. -/
theorem errO_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 37) errO (PerrO c) g st) : Goal k ρ c 37 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ok11, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1, r2, r3, -⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, eb, dw, hout, hpost, hne⟩ := hA.p
  rw [show memcpyLim 483 = [(0, 888, 888 + 288)] from rfl] at ok11
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wErrO ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_call (A := errO) (B := mcE1) (j' := 38) (P' := PmcE1 c) (t := 888) (s := 496)
    (n := 288) he hρ hA rfl rfl rfl rfl rfl hm hpc ok11 r0 r1 r2 r3 (by decide) (by decide)
    (by decide) (by decide) (by decide) hout.seg (hout.seg.gh.keep fun _ _ ↦ rfl) hpost.n
    hpost.nlt fun st2 hk hs hcop hdf2 ↦ ?_).monoR fun st2 h ↦ .inr ⟨38, _, h,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩
  exact ⟨cc, cb, r, y, bo, eb, dw,
    hout.frame he (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto) hk hs
      (fun q h ↦ h.frame he (by decide)) (fun i hi ↦ src_not_copy he (by decide) (by decide) hi)
      hdf2 (fun _ _ ↦ rfl) hout.walked.res,
    hpost, hne,
    (show Img c st.data.dmem dw c.outF 0 0 from fun _ _ h ↦ absurd h (by omega)).grow hs
      (fun i _ hi ↦ absurd hi (by omega)) (by simpa using hcop)
      fun i h1 h2 ↦ by
        rw [← hout.src i (by unfold outBytes; omega), c.src_eq]
        simp only [srcOff, show i < 288 by omega, ↓reduceIte]
        rfl⟩

/-- **An error's or `Ok(false)`'s segment copied out** (`mcE1`, node 38): to `mcE2`. -/
theorem mcE1_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 38) mcE1 (PmcE1 c) g st) : Goal k ρ c 38 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ok12, -⟩ := ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r0, r1, r2, r3, -⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, eb, dw, hout, hpost, hne, himg⟩ := hA.p
  rw [show memcpyLim 489 = [(0, 888 + 288, 888 + 288 + 272)] from rfl] at ok12
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wMcE1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (copy_call (A := mcE1) (B := mcE2) (j' := 39) (P' := PmcE2 c) (t := 888 + 288) (s := 224)
    (n := 272) he hρ hA rfl rfl rfl rfl rfl hm hpc ok12 r0 r1 r2 r3 (by decide) (by decide)
    (by decide) (by decide) (by decide) hout.seg (hout.seg.gh.keep fun _ _ ↦ rfl) hpost.n
    hpost.nlt fun st2 hk hs hcop hdf2 ↦ ?_).monoR fun st2 h ↦ .inr ⟨39, _, h,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩
  exact ⟨cc, cb, r, y, bo, eb, dw,
    hout.frame he (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto) hk hs
      (fun q h ↦ h.frame he (by decide)) (fun i hi ↦ src_not_copy he (by decide) (by decide) hi)
      hdf2 (fun _ _ ↦ rfl) hout.walked.res,
    hpost, hne,
    himg.grow hs (fun i _ hi ↦ out_not_copy he (by decide) hi) (by simpa using hcop)
      fun i h1 h2 ↦ by
        rw [← hout.src i (by unfold outBytes; omega), c.src_eq]
        simp only [srcOff, show ¬i < 288 by omega, show i < 560 by omega, ↓reduceIte]⟩

end

end ProverX64V3Clmul.Execute.SegRun.Worker
