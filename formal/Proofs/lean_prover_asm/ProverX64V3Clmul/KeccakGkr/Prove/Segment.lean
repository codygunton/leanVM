module

public import ProverX64V3Clmul.KeccakGkr.Prove.Ends
public import ProverX64V3Clmul.KeccakGkr.Prove.Callees
public import ProverX64V3Clmul.KeccakGkr.Prove.Run
public import ProverX64V3Clmul.Runtime.Common
public import NativeProver.Transcript.Bytes
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Transcript.X64Tier.SampleVec.Contract
import Elf.X64.Sym.Cfg.RtPost
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Witness::prove`'s segment: `sample_vec` (x86-64)

The segment's challenges, `ps.sample_vec(shape.seg_log())`, called from `c33` (`depth` above
`12`, no segment bit) or `c55`.

- `psAt_keep`: a transcript in memory survives writes off it and off its blocks;
- `seg_pre`, `seg_callPre`: before the first call, with memory the entry's off the frame, `sample_vec`'s
  precondition (`CallPre`) holds with the callees' `S` bytes of stack;
- `SegCall`: a state at the call, and that `sample_vec`'s contract (`CallSpec`) gives its return at `c64` (`P64`: the
  runtime, the transcript after the samples, the segment's `Vec`), or a stop; `seg_call`: a call leaf from `c33` or `c55` is one;
- `c33_step`, `c55_step`, and `to_segCall`: from the entry to the call, with no stop (the asserts on the shape and on the
  block's size hold); `to_seg`: to `c64` or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

/-! ## `sample_vec`'s precondition -/

theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := by
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp [LeanVM.Protocol.KeccakHash.wordBytes]
  rfl

public section

variable [Kraken.Labels] {c : Call}

namespace ProvePre

variable (he : Entry c)
include he

/-- The frame's bytes are on the call's stack. -/
theorem frame_stack' {p : BitVec 64} (hp : InFrame c p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hsub : (rspOf c.m0 - BitVec.ofNat 64 2000).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  unfold InFrame at hp
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hp
  rw [he.stack_iff]
  omega

/-- A byte of a region apart from the call's stack is no frame byte. -/
theorem notFrame {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (ha : Apart c.lo (c.n + 8) b n)
    {p : BitVec 64} (hp : InRange b n p) : ¬InFrame c p := fun hf ↦ by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact he.notStack_of_apart hnw ha hi (he.frame_stack' hf)


/-- **`sample_vec`'s precondition before the first call**: memory the entry's off the frame, RSP
`2000` below the entry's (the call pushed its return address), `out` the segment's `Vec` in the
frame (code offset `472`), the transcript at RSI, `n` below `2^59`; with the callees' `S` bytes of
stack. -/
theorem seg_pre {m : MachineData} (hk : Kept c.m0.dmem m.dmem)
    (hs : SameOutside c.m0.dmem m.dmem (InFrame c))
    (hr : rspOf m = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hdi : reg m .rdi = c.base + BitVec.ofNat 64 488) (hsi : reg m .rsi = reg c.m0 .rdx)
    (hdx : (reg m .rdx).toNat < 2 ^ 59) (hdf : m.df = false) :
    SampleVecPre c.rt c.S c.σ c.sp c.pf c.os c.h m := by
  obtain ⟨hnwL, hstkL, -, hpwL⟩ := he.apartRest
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hnotF : ∀ r ∈ (rcAddr, rcSize) :: (reg c.m0 .rdx, psSize) :: c.h.blocks, ∀ p,
      InRange r.1 r.2 p → ¬InFrame c p :=
    fun r hr p hp ↦ he.notFrame (hnwL r hr) (hstkL r hr) hp
  have hlo : rspOf m - BitVec.ofNat 64 c.S = c.lo := by
    show _ = rspOf c.m0 - BitVec.ofNat 64 (c.S + 2000)
    rw [hr, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have hb488 : (c.base + BitVec.ofNat 64 488).toNat = c.base.toNat + 488 :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨ProverX64V3Clmul.Runtime.RtPre.of_push (j := 2000) he.rt hr hk hs, (by call_rule hdf), ?_, ?_, hdx,
    ?_, ?_⟩
  · rw [hsi]
    exact psAt_keep he.ps hs (fun p hp ↦
      ⟨fun hin ↦ hnotF _ (.tail _ (.head _)) p hin hp,
        fun ⟨r, hr, hin⟩ ↦ hnotF r (.tail _ (.tail _ hr)) p hin hp⟩) he.psBlocks_live
  · exact bytesAt_agree he.rc fun i hi ↦ hs _
      (hnotF _ (.head _) _ (inRange_of_lt _ (by rw [rcBytes_length] at hi; exact hi)))
  · rw [hdi, hsi]
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
      List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpwL⟩⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · show NoWrap (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8)
        rw [hlo]; unfold NoWrap; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · unfold NoWrap; simp only; omega
      · exact hnwL r hr
    · show Apart (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8) r.1 r.2
      rw [hlo]
      rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart; simp only; omega
      · exact Apart.sub (o := 0) (hstkL r hr) (by omega) (by omega)
    · exact Apart.sub (o := c.n - 2008 + 488) (hstkL r hr) (by simp only; omega) (by omega)
  · rintro p ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only at hin
    · rw [hdi] at hin
      rw [inRange_iff (by omega), hb488] at hin
      exact he.rt.2.2.2.1 p (by rw [he.stack_iff]; omega)
    · rw [hsi] at hin
      exact he.outOwn p (.inr (.inr hin))
    · exact he.outOwn p (.inr (.inl hin))

/-- **`sample_vec`'s precondition at this call site** (`CallPre`): `seg_pre`'s, the alignment of RSP, and the two objects off the runtime's GOT
slots, the segment's `Vec` data memory. -/
theorem seg_callPre {m : MachineData} (hk : Kept c.m0.dmem m.dmem)
    (hs : SameOutside c.m0.dmem m.dmem (InFrame c))
    (hr : rspOf m = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hdi : reg m .rdi = c.base + BitVec.ofNat 64 488) (hsi : reg m .rsi = reg c.m0 .rdx)
    (hdx : (reg m .rdx).toNat < 2 ^ 58) (hdf : m.df = false) :
    ProverAsm.Transcript.X64Tier.SampleVec.CallPre c.rt c.S c.σ c.sp c.pf c.os c.h m := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hrt : (rspOf m).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hb488 : (c.base + BitVec.ofNat 64 488).toNat = c.base.toNat + 488 :=
    toNat_add_ofNat _ _ (by omega)
  have hstk : ∀ p, InRange (reg m .rdi) 24 p → scratchRet c.m0 c.n p := fun p hp ↦ by
    rw [hdi, inRange_iff (by omega), hb488] at hp
    rw [he.stack_iff]; omega
  refine ⟨he.seg_pre hk hs hr hdi hsi (by omega) hdf, by rw [hrt]; have := he.rsp16; omega, hdx,
    fun l hl i hi h ↦ he.rt.2.2.2.2.2 l hl i hi (hstk _ h), fun i hi ↦ hk _ ?_, by rw [hsi]; exact he.gotApart.2⟩
  have hin := hstk _ (inRange_of_lt (reg m .rdi) hi)
  unfold scratchRet at hin
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
  rw [e]
  exact he.rt.1.2.2 j hj

end ProvePre


/-! ## The call -/

/-- The segment's challenges: `shape.seg_log()`. -/
@[expose] def segN (c : Call) : Nat :=
  (⟨c.w.shape.nLog, c.w.shape.depth⟩ : ProverAsm.Model.KeccakGkr.Shape).segLog

/-- The segment's challenges. -/
abbrev segment (c : Call) : List LeanVM.Parameters.E :=
  (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)).1

/-- The transcript's sponge after the segment's challenges. -/
abbrev sp1 (c : Call) : Sponge := (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)).2

/-- The segment's block (pointer ghost `36`, capacity `35`): none for no challenge. -/
@[expose] def segBl (c : Call) (g : Nat → BitVec 64) : List Region :=
  if segN c = 0 then [] else [(g 36, 24 * (g 35).toNat)]

omit [Kraken.Labels] in
/-- A squeeze leaves no grind's challenge waiting. -/
theorem sampled_ground (sp : Sponge) : (ProverAsm.Statement.Transcript.sampled sp).2.ground = none := by
  unfold ProverAsm.Statement.Transcript.sampled LeanVM.Protocol.Compile.squeeze
  cases hg : sp.ground with
  | some _ => rfl
  | none => simpa [LeanVM.Protocol.Compile.duplex] using hg

omit [Kraken.Labels] in
/-- Challenges drawn from a sponge with no grind's challenge waiting leave none waiting. -/
theorem sampledN_ground : ∀ (sp : Sponge) (n : Nat), sp.ground = none →
    (ProverAsm.Statement.Commit.X64.sampledN sp n).2.ground = none
  | _, 0, h => h
  | sp, n + 1, _ => sampledN_ground _ n (sampled_ground sp)

omit [Kraken.Labels] in
/-- After the segment's challenges, no grind's challenge waits . -/
theorem sp1_ground (h : c.sp.ground = none) : (sp1 c).ground = none :=
  sampledN_ground _ _ h

omit [Kraken.Labels] in
theorem length_sampledN (sp : Sponge) :
    ∀ n, (ProverAsm.Statement.Commit.X64.sampledN sp n).1.length = n
  | 0 => rfl
  | n + 1 => by
    simp only [ProverAsm.Statement.Commit.X64.sampledN, List.length_cons]
    rw [length_sampledN _ n]

/-- **The facts from the segment on**, the run's blocks `bl`: the direction flag clear, `depth`
and `n_log`; the run, the transcript after the segment's challenges; the segment's `Vec` (ghosts
`35` to `37`) holding them. -/
structure PK (c : Call) (bl : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  run : ∃ lines, Run c lines bl (sp1 c) d
  seg : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At (fun _ ↦ True)) d.dmem
    (g 36).toNat (segment c)
  len : g 37 = BitVec.ofNat 64 (segment c).length
  cap : (segment c).length ≤ (g 35).toNat ∧ (g 35).toNat < 2 ^ 63
  /-- The run's blocks are apart. -/
  disj : bl.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  /-- No challenge, no buffer: the capacity `0`. -/
  segCap0 : segN c = 0 → g 35 = 0

/-- **After `sample_vec`** (`c64`): `PK` with the segment's block. -/
abbrev P64 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop := PK c (segBl c g) g d

omit [Kraken.Labels] in
theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64}
    (h : (d1.get? a).isNone) : (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Kraken.Labels] in
theorem sub_add_8 (x : BitVec 64) : x - BitVec.ofNat 64 2008 + BitVec.ofInt 64 8 =
    x - BitVec.ofNat 64 2000 := by
  rw [show BitVec.ofNat 64 2008 = BitVec.ofNat 64 2000 + BitVec.ofInt 64 8 from rfl,
    ← BitVec.sub_sub, BitVec.sub_add_cancel]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The state at the segment's `sample_vec` call**: the call returns to directive `64`, its arguments are the transcript and the segment's number of
challenges, and it meets the callee's precondition. From the callee's contract the run reaches `c64`, or a stop. -/
structure SegCall (k : Nat) (c : Call) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! sampleVecSym
  ret : retOf st.data = Host.addrOf (k + 64)
  rsi : reg st.data .rsi = reg c.m0 .rdx
  rdx : (reg st.data .rdx).toNat = segN c
  pre : ProverAsm.Transcript.X64Tier.SampleVec.CallPre c.rt c.S c.σ c.sp c.pf c.os c.h st.data
  run : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec c.rt c.S → Eventually (step1 Host.exe) (fun st2 ↦
    Refused k st st2 ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g' st2 (rtRel (RelC c))) st

/-- **The segment's `sample_vec` call**, from a cut `A` over the entry's regions before any call. -/
theorem seg_call (he : Entry c) {A : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hA3 : A.rs[3]? = some (Reg64.rdx.idx, 288)) (hborn : A.born = []) (hPS : PS c g st.data)
    {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call sampleVecSym 64))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : S.reg .rdi = some (.ptr 0 488)) (hrsi : S.reg .rsi = some (.ptr 3 0))
    (hdx : (reg st1.data .rdx).toNat = segN c)
    (hok : callOk2 [] [] segRes A c64 8 S lim0 segClim [] = true)
    (hcv : (A.dirty ++ lim0 ++ segClim).all (covered [] (exOf [] segRes) A c64) = true) :
    SegCall k c st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hb0 := region0 hA hA0
  have hb3 : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .rdx, 288) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hA3]
    simp only [Option.map_some]
    rw [hA.fixed.regs .rdx]
  have hs1 := keep_leaf he hA hA0 hm hW hPS.keep
  have hk1 : Kept c.m0.dmem st1.data.dmem := fun p hp ↦ by
    by_cases hf : InFrame c p
    · exact (hA.kept.trans (hm.kept_ro hA.wf)).getRt (he.stack_not_rel (he.frame_stack' hf)) hp
    · rw [hs1 p hf]; exact hp
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 488 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 488 = _
    rw [Env.base_eq hb0]
    rfl
  have hsi1 : reg st1.data .rsi = reg c.m0 .rdx := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (A.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3]
    exact BitVec.add_zero _
  have hseg5 : segN c ≤ 5 := by
    obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
    unfold segN ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
    simp only
    generalize c.w.shape.depth = d at hd0 hd24 hdvd
    interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide
  have hpre := he.seg_callPre hk1 hs1 hr1 hdi1 hsi1 (by rw [hdx]; omega) (hm.df.trans hPS.df)
  refine ⟨hpc.1, hpc.2, hsi1, hdx, hpre, fun hsv ↦ ?_⟩
  let env := A.envAt k g st.data
  let Rc : BitVec 64 → Prop := fun a ↦
    c.σ.own a ∨ InRange c.lo (c.S - 8) a ∨ (st1.data.dmem.get? a).isNone
  refine sub_back (.head _) (.refl _) hpc ((At2.callS (Stp := ProverAsm.Runtime.AllocStop) (B := c64) (P' := P64 c) (H' := NoH) hA hm hpc
    (hsv c.σ c.sp c.pf c.os c.h) hpre rfl (σ := []) (res := []) (resM := segRes) (p := 8)
    (lim := lim0) (clim := segClim) (cp := []) (Rc := Rc) hok fun st2 hpost ↦ ?_).mono
    fun st2 h ↦ h.elim (fun h ↦ .inl ⟨_, h⟩) fun h ↦ .inr (.of_stop h))
  obtain ⟨⟨σ', hrp, hdf2, hno, hps2, hvec, cap, ptr, hcapW, hptrW, hlive⟩, -⟩ := hpost
  rw [hsi1, hdx] at hps2
  rw [hdi1, hdx] at hvec
  have hlo : rspOf st1.data - BitVec.ofNat 64 c.S = c.lo := by
    show _ = rspOf c.m0 - BitVec.ofNat 64 (c.S + 2000)
    rw [hr1, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have hb488 : (c.base + BitVec.ofNat 64 488).toNat = c.base.toNat + 488 :=
    toNat_add_ofNat _ _ (by omega)
  have hpsw : NoWrap (reg c.m0 .rdx) psSize := he.apart3.2.1
  unfold NoWrap at hpsw
  have hmap1 : ∀ r b n, env.regions[r]? = some (b, n) → ∀ i < n,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
  refine ⟨⟨(hrp.2.2.2.1).mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
      hrp.1.2.map_rt fun p hp ↦ hp.elim (fun h ↦ ⟨.inl h, .inl (.inl h)⟩) False.elim,
      hrp.1.1⟩, fun q hq ↦ (by cases hq), fresh2_none (Nat.le_refl _), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] segRes env st2.data) hcv
      (H' := NoH (gC [] [] segRes env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · -- the callee's writes
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · unfold scratch at h
      rw [hlo, inRange_iff (by omega)] at h
      by_cases hlt : a.toNat < c.lo.toNat + (c.S - 8)
      · exact .inr (.inl (.inr (.inl (by rw [inRange_iff (by omega)]; omega))))
      · exact .inl ⟨cstk, by simp [segClim], c.base, 2016, hb0, by simp only [cstk]; omega,
          by simp only [cstk]; omega⟩
    · rcases h with h | h
      · rw [hdi1, inRange_iff (by omega), hb488] at h
        exact .inl ⟨(0, 488, 512), by simp [segClim], c.base, 2016, hb0, by simp only; omega,
          by simp only; omega⟩
      · rw [hsi1, inRange_iff (by omega)] at h
        exact .inl ⟨(3, 0, 288), by simp [segClim], _, 288, hb3, by simp only; omega,
          by simp only [psSize] at h ⊢; omega⟩
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (unm_of_kept hk1 h)
  · have hout := hA.outer r b n hr (by rw [hborn]; exact List.not_mem_nil) i hi
    rcases h with h | h | h
    · exact hout (.inl h)
    · exact hout (.inr (.inl h))
    · have := hmap1 r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      simp at this
  · simp only [c64, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c64.regions (gC [] [] segRes env st2.data))[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · -- `P64`: the run with the segment's block, the segment's `Vec`.
    rw [hdi1] at hcapW hptrW
    simp only [hdx] at hlive
    have hb0' : env.base 0 = c.base := Env.base_eq hb0
    obtain ⟨cap', ptr', hc', hp', hl', hle, hcap63, hsl⟩ := hvec
    have e35 : gC [] [] segRes env st2.data 35 = BitVec.ofNat 64 cap := by
      show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 488) = _
      rw [hb0']
      exact word_of_wordAt hcapW
    have e36 : gC [] [] segRes env st2.data 36 = BitVec.ofNat 64 ptr := by
      show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 496) = _
      rw [hb0', show c.base + BitVec.ofNat 64 496 = c.base + BitVec.ofNat 64 488 + 8#64 by
        rw [BitVec.add_assoc]; rfl]
      exact word_of_wordAt hptrW
    have e37 : gC [] [] segRes env st2.data 37 = BitVec.ofNat 64 (segment c).length := by
      show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 504) = _
      rw [hb0', show c.base + BitVec.ofNat 64 504 = c.base + BitVec.ofNat 64 488 +
        BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl]
      exact word_of_wordAt (wordAt_of_natAt hl')
    have hcc : cap = cap' := hcapW.2.symm.trans (wordAt_of_natAt hc').2
    have hpp : ptr = ptr' := hptrW.2.symm.trans (wordAt_of_natAt hp').2
    subst hcc hpp
    have hcapLt : cap < 2 ^ 64 := Nat.lt_of_lt_of_le hc'.1 (by norm_num)
    have hptrLt : ptr < 2 ^ 64 := Nat.lt_of_lt_of_le hp'.1 (by norm_num)
    have hrun1 : RunAt c c.lines [] c.sp c.σ st1.data :=
      (RunAt.entry he).write he hk1 hs1
        fun p hp ↦ .inl (he.frame_stack' hp)
    have hf2 : Frame c.rt c.σ σ' (fun p ↦ scratch st1.data c.S p ∨
        InRange (reg st1.data .rdi) 24 p ∨ InRange (reg st1.data .rsi) psSize p)
        (fun _ ↦ False) st1.data st2.data := by
      refine ⟨hrp.1.2, hrp.2.1, hrp.2.2.1, fun p hp ↦ hrp.2.2.2.1 p fun h ↦ hp ?_,
        fun p ho ↦ (hno p ho).elim .inl fun h ↦ .inr (.inl h), hrp.got, hrp.threads⟩
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr h))
      · exact .inr (.inr (.inr h))
    refine ⟨hdf2, hPS.g30, hPS.g31, ⟨c.lines, σ', hrun1.call he hf2 (fun p hp ↦ ?_) (fun p h ↦ h.elim)
        (fun b hb ↦ .inl ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_) hps2⟩, ?_, e37, ?_, by
          unfold segBl; split
          · exact List.Pairwise.nil
          · exact List.pairwise_singleton _ _, fun h0 ↦ ?_⟩
    · rcases hp with hp | hp | hp
      · exact .inl (he.scratch_call hr1 hp)
      · rw [hdi1] at hp
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
        rw [add_add_ofNat]
        exact .inl (he.frame_stack (by omega))
      · rw [hsi1] at hp
        exact .inr hp
    · rcases hlive with ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> rw [h]
      · exact hb
      · exact List.mem_cons_of_mem _ hb
    · rcases hlive with ⟨-, -, h⟩ | ⟨-, h, hbn⟩ <;> rw [h] at hb
      · exact .inl hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr fun q hq ↦ ⟨hrun1.born ((hbn q hq).imp id id), (hrun1.off_of_born he ((hbn q hq).imp id id)).1⟩
        · exact .inl hb
    · unfold segBl at hb
      split at hb
      · exact absurd hb List.not_mem_nil
      · rename_i hn0
        rw [List.mem_singleton] at hb
        subst hb
        rcases hlive with ⟨h0, -⟩ | ⟨-, h, hbn⟩
        · exact absurd h0 hn0
        rw [e35, e36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt]
        refine ⟨by rw [h]; exact List.mem_cons_self, fun q hq ↦ ⟨?_,
          hrun1.off_of_born he ((hbn q hq).imp id id)⟩⟩
        exact ((hbn q hq).imp id (unm_of_kept hk1)).imp_right .inl
    · rw [e36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptrLt]
      exact hsl
    · rw [e35, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt]
      exact ⟨hle, hcap63⟩
    · rcases hlive with ⟨-, hc0, -⟩ | ⟨hpos, -⟩
      · rw [e35, hc0]; rfl
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hpos)

omit [Host] in
theorem segN_24 (h : c.w.shape.depth = 24) : segN c = 0 := by
  simp [segN, ProverAsm.Model.KeccakGkr.Shape.segLog, ProverAsm.Model.KeccakGkr.Shape.segments, h,
    LeanVM.log2Ceil, LeanVM.bitLength]

/-- The code's `seg_log` after the second division. -/
theorem segS_eval {env : Env} (he : Entry c) (h12 : c.w.shape.depth ≤ 12)
    (hq : env.vars 34 = BitVec.ofNat 64 (24 / c.w.shape.depth)) :
    (segS.eval env).toNat = segN c := by
  obtain ⟨hd0, -, hdvd⟩ := depth_facts he
  unfold segN ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
  simp only [segS, Sym.eval, hq]
  generalize c.w.shape.depth = d at hd0 h12 hdvd
  interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide

/-- The block's size as the assert before the segment computes it, from `n_log` and the quotient `24 / depth`: `1` shifted by
`n_log + 64 - clz(25 · quotient - 1)`. -/
def sizeV (n q : BitVec 64) : BitVec 64 :=
  let z := UnOp.apply (.zext .W8) .W32 q
  let f := BinOp.apply .add .W64 z (BinOp.apply .mul .W64 z 4#64)
  let s := BinOp.apply .add .W64 f (BinOp.apply .mul .W64 f 4#64)
  BinOp.apply .shl .W64 1#64 (BinOp.apply .add .W32 n (BinOp.apply .sub .W64 64#64 (UnOp.apply .clz .W64 (BinOp.apply .sub .W64 s 1#64))))

omit [Host] in
theorem sizeV_eq : ∀ d ∈ [1, 2, 3, 4, 6, 8, 12, 24], ∀ n < 59, n + LeanVM.log2Ceil (25 * (24 / d)) < 64 →
    sizeV (BitVec.ofNat 64 n) (BitVec.ofNat 64 (24 / d)) = BitVec.ofNat 64 (2 ^ (n + LeanVM.log2Ceil (25 * (24 / d)))) := by heavy_decide

variable (hp : Placed WitnessProve.code k) (he : Entry c)
include hp he

/-- **From `c33`**: the second division (`depth` at most `12`), or, with one segment, `sample_vec`'s call. -/
theorem c33_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c33 (P33 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c54 (P54 c) g' st' (rtRel (RelC c))) ∨ SegCall k c st') st := by
  obtain ⟨hP, h32⟩ := hA.p
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  obtain ⟨-, hW1, hz⟩ := w33_ok
  obtain ⟨c1, c2, c3, c4, cW⟩ := w33_call
  have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) =
      decide (c.w.shape.depth ≤ 12) :=
    le_cond hP.g30 (by omega) (by decide)
  refine At2.walk hp hA w33 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the committed block's size is not `2 ^ (n_log + slot_log)`
    have h : (!(g 8 == sizeV (g 31) (g 32))) = true := hc.1
    have hsz : (reg c.m0 .r8).toNat = 2 ^ (c.w.shape.nLog + LeanVM.log2Ceil (25 * (24 / c.w.shape.depth))) := he.committed.1.trans he.block
    have hlt : c.w.shape.nLog + LeanVM.log2Ceil (25 * (24 / c.w.shape.depth)) < 64 := by
      rw [← Nat.pow_lt_pow_iff_right (a := 2) (by decide), ← hsz]; exact (reg c.m0 .r8).isLt
    have hmem : c.w.shape.depth ∈ [1, 2, 3, 4, 6, 8, 12, 24] := by
      revert hdvd; clear hlt hsz h
      generalize c.w.shape.depth = d at hd0 hd24
      intro hdvd
      interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide
    have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
    rw [hP.g31, h32, sizeV_eq _ hmem _ he.nLog59 hlt, h8, ← hsz, BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_self_eq_true] at h
    exact Bool.noConfusion h
  · have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) = true := hc.1
    rw [hle, decide_eq_true_eq] at h1
    refine .done _ (.inl ⟨_, At2.nextF (B := c54) (P' := P54 c) (H' := NoH) hA hm hpc e54
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (covered_cov (fun _ _ ↦ rfl) e54_cov fun a h ↦ h) ?_⟩)
    · simp only [c54, base, List.mem_singleton] at hq
      subst hq
      refine align0 he ?_
      show (c54.regions (gOf σ54 (c33.envAt k g st.data)))[0]? = _
      rw [Cut.regions_get]
      show some (g 17, 2016) = _
      rw [hA.fixed.base_eq]
    · exact ⟨⟨hm.df.trans hP.df, hP.g30, hP.g31, keep_leaf he hA rfl hm hW1 hP.keep⟩, h1,
        quotS_eval hP.g30 hdvd hd0, isZ24_eval hz⟩
  · have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) = false := hc.1
    rw [hle, decide_eq_false_iff_not] at h1
    have h24 : c.w.shape.depth = 24 := by
      revert hdvd h1 hd24
      generalize c.w.shape.depth = d
      intro hd24 hdvd h1
      interval_cases d <;> first | rfl | (exfalso; revert hdvd; decide)
    refine .done _ (.inr (seg_call he hA rfl rfl rfl hP hm hpc cW c1 c2 c3 ?_ e64a e64a_cov))
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c4, segN_24 h24]
    rfl

/-- **From `c55`**: `sample_vec`'s call. -/
theorem c55_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c55 (P55 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (SegCall k c) st := by
  obtain ⟨hP, h12, h34⟩ := hA.p
  obtain ⟨c1, c2, c3, c4, cW⟩ := w55_call
  refine At2.walk hp hA w55 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ (seg_call he hA rfl rfl rfl hP hm hpc cW c1 c2 c3 ?_ e64b e64b_cov), trivial⟩
  rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c4]
  exact segS_eval he h12 h34


/-- **From the entry to the segment's call**, with no stop. -/
theorem to_segCall : Eventually (step1 Host.exe) (SegCall k c) ⟨c.m0, Host.addrOf k⟩ := by
  refine (entry_step hp he).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (c32_step hp he hA).bind fun st hA ↦ ?_
  refine (c33_step hp he hA).bind fun st h ↦ ?_
  rcases h with ⟨g, hA⟩ | h
  · exact (c54_step hp he hA).bind fun st hA ↦ c55_step hp he hA
  · exact .done _ h

/-- **From the entry to the segment**: a stop, or `sample_vec`'s return at `c64`. -/
theorem to_seg (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec c.rt c.S) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k ⟨c.m0, Host.addrOf k⟩ st ∨
      ∃ g, At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g st (rtRel (RelC c))) ⟨c.m0, Host.addrOf k⟩ :=
  thenRun (to_segCall hp he) fun _ h ↦ h.run hsv

end

end ProverX64V3Clmul.KeccakGkr.Prove
