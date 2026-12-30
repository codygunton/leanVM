module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalkG
public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalk8
public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalk4
public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalk2
public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalk1
public import ProverAsm.Witness.X64.Tramp.Fc.SliceWalkF
public import ProverAsm.Witness.X64.Tramp.Slice.Mem

/-!
# The slice's gather and transpose on the machine

From the word loop's head (`181`, `.LBB206_21`), `from_committed`'s slice gathers the 64 rows of
the lane and word (`64` instances `200` bytes apart from `RDX + 12800·R8`) into the frame's words
from `864` (`swG`), and runs the transpose's five stages (`sw8` to `swF`) to the scatter (`635`),
the transposed words at `352`.

- `SGatherOk m`: the stages' frame and constants, the frame pointers, the rows data memory apart
  from the frame;
- `sGather_spec` (`181 → 394`): bit `c` of the frame word `z` from `864` is bit `c` of row
  `(gatherSrcF z c).1`;
- `sTranspose_spec` (`394 → 635`): bit `c` of the frame word `z` from `352` is a bit of a frame word
  from `864` at the start (`chainF`); with `chain_ok`, the transpose (`SliceBody`'s `sWord_mid`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frame's bytes the gather and the fix write from `f`: from `96` to `160` and from `192` to
`1376`. -/
def SFrameW (f p : BitVec 64) : Prop := FrameRange f 96 160 p ∨ FrameRange f 192 1376 p

section
variable [Kraken.Labels]

/-- The rows' address at a machine state: `RDX + 12800·R8`. -/
def sRowsOf (m : MachineData) : BitVec 64 := reg m .rdx + reg m .r8 * 12800#64

/-- The gather's ghosts: RDX and R8. -/
def sgVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 18 then reg m .rdx else if j = 19 then reg m .r8 else 0

/-- The gather's environment: the stages', and the rows. -/
def sgEnv (m : MachineData) : Env := fcT.env m [(sRowsOf m, sRowsSize)] (sgVars m)

/-- **The gather's start**: the stages' frame and constants, the frame pointers, the rows data
memory, not wrapping, apart from the frame. -/
structure SGatherOk (m : MachineData) : Prop extends Transpose.FrameOk fcT m where
  regs : ∀ p ∈ stRegs, m.regs.get64 p.1 = symVal (rspOf m) p.2
  rows : Mapped m.dmem (sRowsOf m) sRowsSize
  rowsNoWrap : NoWrap (sRowsOf m) sRowsSize
  rowsApart : Apart (rspOf m) fcFrameBytes (sRowsOf m) sRowsSize

end

end

public section

theorem stRegs_ok : ∀ p ∈ stRegs, SymOk p.2 = true := by decide

/-- **A stage's sources**: `SrcIs` at a word and a bit. -/
theorem srcIs_get {S : SState} {base lo : Nat} {f : Nat → Nat → Nat × Nat}
    (h : ∀ i < 8, SrcIs S base lo f (chunk8 i) = true) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    bitIs (loadSym S.mem 0 (base + 8 * z) 8) c (.load 0 (lo + 8 * (f z c).1) 8, (f z c).2) = true ∧
      (f z c).1 < 64 ∧ (f z c).2 < 64 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp (h (z / 8) (by omega)) z mem_chunk8) c
    (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **A stage's bits** by its sources `f`: bit `c` of word `z` from `base` at the leaf is bit
`(f z c).2` of word `(f z c).1` from `lo` at the start. -/
theorem stage_bits_of [Kraken.Labels] {T : Setting} {m d : MachineData} {S : SState}
    {regs : List (Reg64 × Sym)} {vregs : List (RegMm × List Sym)} (h : StageOk T m regs vregs)
    (hf : FormsOk regs vregs = true) (hm : Match (T.env m) S d) {base lo : Nat}
    {f : Nat → Nat → Nat × Nat} (hs : ∀ i < 8, SrcIs S base lo f (chunk8 i) = true)
    (hb : base + 512 ≤ T.frameSize)
    (hlo : lo + 512 ≤ T.frameSize) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (base + 8 * z))).getLsbD c =
      (word m.dmem (rspOf m + BitVec.ofNat 64 (lo + 8 * (f z c).1))).getLsbD (f z c).2 := by
  obtain ⟨h1, h2, -⟩ := srcIs_get hs hz hc
  rw [word_leaf (stage_wf h) hm (by omega), word_start h hf (by omega), getLsbD_of_bitIs _ hc h1]
  rfl

/-- The composed sources are the transpose. -/
theorem chainF_eq {z c : Nat} (hz : z < 64) (hc : c < 64) :
    (chainF z c).1 < 64 ∧ (chainF z c).2 < 64 ∧ gatherSrcF (chainF z c).1 (chainF z c).2 = (c, z) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp chain_ok z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

variable [Kraken.Labels]

theorem sgEnv_rows (m : MachineData) :
    (sgEnv m).regions[sRowsRegion]? = some (sRowsOf m, sRowsSize) :=
  env_regions_xs fcT m 0

/-- **The gather's environment is well formed.** -/
theorem sGather_wf {m : MachineData} (h : SGatherOk m) : (sgEnv m).WFRo :=
  env_wf h.toFrameOk fun e he ↦ by
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨h.rows, h.rowsNoWrap, h.rowsApart⟩

/-- **The template describes the gather's start.** -/
theorem sGather_match {m : MachineData} (h : SGatherOk m) : Match (sgEnv m) sgS m := by
  refine tpl_match h.toFrameOk (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ by cases hw)
    (fun p hp ↦ by cases hp)
  · rcases List.mem_append.mp hp with hp | hp
    · rw [h.regs p hp]; exact (eval_symVal (stRegs_ok p hp)).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hp
    subst hp
    show sRowsAddr.eval (sgEnv m) = (sgEnv m).base sRowsRegion + BitVec.ofInt 64 0
    rw [Env.base_eq (sgEnv_rows m)]
    simp [sRowsAddr, Sym.eval, BinOp.apply, sgEnv, Setting.env, Tpl.env, Env.ofMachine, sgVars,
      sRowsOf, NativeRustcX64.reg]

/-- **A gathered bit** is its row's bit at the start. -/
theorem sGather_bit {m d : MachineData} (h : SGatherOk m) (hm : Match (sgEnv m) swG.S0 d) {z c : Nat}
    (hz : z < 64) (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (864 + 8 * z))).getLsbD c =
      (word m.dmem (sRowsOf m + BitVec.ofNat 64 (200 * (gatherSrcF z c).1))).getLsbD c := by
  have hb : bitIs (loadSym swG.S0.mem 0 (864 + 8 * z) 8) c
      (.load sRowsRegion (200 * (gatherSrcF z c).1) 8, c) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (swG_src (z / 8) (by omega)) z mem_chunk8) c
      (List.mem_range.mpr hc)
  have hr : (gatherSrcF z c).1 < 64 := by simp only [gatherSrcF]; omega
  have hwf := sGather_wf h
  rw [word_of_loadInt (hm.loadSym_ro hwf (r := 0) rfl
    (by simp only [fcT, fcFrameBytes]; omega) (by decide)).1]
  rw [word_of_loadInt ((sGather_match h).load_mem0_ro hwf (sgEnv_rows m)
    (by simp only [sRowsSize]; omega) (by decide) (fun _ _ _ ↦ rfl)).1]
  rw [getLsbD_of_bitIs _ hc hb]
  rfl

end

section
variable [Host]

/-- **The gather** (`181 → 394`): the next stage's start, bit `c` of the frame word `z` from `864`
bit `c` of row `(gatherSrcF z c).1`; RDX, the registers of `sKeep` but R8 kept, R8 incremented; memory
outside the frame's bytes `SFrameW` the start's. -/
public theorem sGather_spec {Rd Wr : BitVec 64 → Prop} {k : Nat} (hp : Placed fcCode k) {m : MachineData} (h : SGatherOk m)
    (hin : fcT.In Rd Wr (rspOf m)) (hr : ∀ i < sRowsSize, Rd (sRowsOf m + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 394) ∧
      StageOk fcT st.data j8Regs j8Vregs ∧ rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (864 + 8 * z))).getLsbD c =
        (word m.dmem (sRowsOf m + BitVec.ofNat 64 (200 * (gatherSrcF z c).1))).getLsbD c) ∧
      (∀ r ∈ sKeep, r ≠ .r8 → reg st.data r = reg m r) ∧ reg st.data .r8 = reg m .r8 + 1#64 ∧
      st.data.df = m.df ∧ Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (SFrameW (rspOf m)))
      ⟨m, Host.addrOf (k + 181)⟩ := by
  have hn := swG_next
  have hwf := sGather_wf h
  refine ProverAsm.Runtime.walk_thenIn hp swG hwf (Transpose.env_in hin fun e he ↦ by
    obtain rfl := List.mem_singleton.1 he; exact hr) ⟨trivial, trivial⟩ rfl (sGather_match h) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have he : EndOk fcT swG.S0 96 1376 = true := by
    simp only [NextOk, Bool.and_eq_true] at hn; exact hn.1.1
  obtain ⟨hs, -⟩ := end_of_leaf hwf hm he
  obtain ⟨hrdx, hr8, hkeep, hlim⟩ := swG_regs
  refine .done _ ⟨hpc, stageOk_of_leaf h.toFrameOk hwf hm hn rfl, hs,
    fun z hz c hc ↦ sGather_bit h hm hz hc, fun r hr hr8' ↦ ?_, ?_, hm.df, hm.kept_ro hwf,
    (hm.sameOutside_within hwf hlim).mono fun a hx ↦ ?_⟩
  · simp only [sKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact hm.regs _ _ hrdx
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact absurd rfl hr8'
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
    · exact hm.regs _ _ (keeps_get hkeep (by simp))
  · rw [NativeRustcX64.reg, hm.regs _ _ hr8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hx
    have hr0 : (sgEnv m).regions[0]? = some (rspOf m, fcFrameBytes) := rfl
    simp only [sLim, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;>
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only [SFrameW, FrameRange] at h1 h2 ⊢
      omega

/-- **The transpose's stages** (`394 → 635`): bit `c` of the frame word `z` from `352` is the bit
`chainF z c` of a frame word from `864` at the start; RSP, `sKeep` and the direction flag kept;
the next walk's start (`StageOk` with RDI `0`); memory kept mapped, the same outside `SFrameW`. -/
public theorem sTranspose_spec {Rd Wr : BitVec 64 → Prop} {k : Nat} (hp : Placed fcCode k) {m : MachineData}
    (h : StageOk fcT m j8Regs j8Vregs) (hin : fcT.In Rd Wr (rspOf m)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 635) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (352 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (864 + 8 * (chainF z c).1))).getLsbD
          (chainF z c).2) ∧
      (∀ r ∈ sKeep, st.data.regs.get64 r = m.regs.get64 r) ∧
      StageOk fcT st.data (stRegs ++ [(.rdi, .lit 0)]) [] ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (SFrameW (rspOf m)))
      ⟨m, Host.addrOf (k + 394)⟩ := by
  have hp' : Placed fcT.code k := hp
  refine (stage_stepIn hp' sw8 sw8_next rfl rfl h hin).bindR fun st1 hst1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hm1, h1, hs1, hr1, ho1⟩ := hst1
  simp only at hpc1; subst hpc1
  refine (stage_stepIn hp' sw4 sw4_next rfl rfl h1 (hin.of_eq hs1)).bindR fun st2 hst2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hm2, h2, hs2, hr2, ho2⟩ := hst2
  simp only at hpc2; subst hpc2
  refine (stage_stepIn hp' sw2 sw2_next rfl rfl h2 ((hin.of_eq hs1).of_eq hs2)).bindR fun st3 hst3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hm3, h3, hs3, hr3, ho3⟩ := hst3
  simp only at hpc3; subst hpc3
  refine (stage_stepIn hp' sw1 sw1_next rfl rfl h3 (((hin.of_eq hs1).of_eq hs2).of_eq hs3)).bindR fun st4 hst4 ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  obtain ⟨hpc4, hm4, h4, hs4, hr4, ho4⟩ := hst4
  simp only at hpc4; subst hpc4
  refine (stage_stepIn hp' swF swF_next rfl rfl h4 ((((hin.of_eq hs1).of_eq hs2).of_eq hs3).of_eq hs4)).monoR fun st hst ↦ ?_
  obtain ⟨hpc5, hm5, h5, hs5, hr5, ho5⟩ := hst
  simp only at hs1 hs2 hs3 hs4 hr1 hr2 hr3 hr4 ho1 ho2 ho3 ho4
  rw [hs1] at hs2; rw [hs2] at hs3; rw [hs3] at hs4; rw [hs4] at hs5
  refine ⟨hpc5, hs5, fun z hz c hc ↦ ?_, fun r hr ↦ ?_, h5, ?_, ?_, ?_⟩
  · obtain ⟨-, a1, b1⟩ := srcIs_get swF_src hz hc
    obtain ⟨-, a2, b2⟩ := srcIs_get sw1_src a1 b1
    obtain ⟨-, a3, b3⟩ := srcIs_get sw2_src a2 b2
    obtain ⟨-, a4, b4⟩ := srcIs_get sw4_src a3 b3
    have e5 := stage_bits_of h4 rfl hm5 swF_src (by decide) (by decide) hz hc
    have e4 := stage_bits_of h3 rfl hm4 sw1_src (by decide) (by decide) a1 b1
    have e3 := stage_bits_of h2 rfl hm3 sw2_src (by decide) (by decide) a2 b2
    have e2 := stage_bits_of h1 rfl hm2 sw4_src (by decide) (by decide) a3 b3
    have e1 := stage_bits_of h rfl hm1 sw8_src (by decide) (by decide) a4 b4
    simp only [hs4, hs3, hs2, hs1] at e5 e4 e3 e2
    exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
  · rw [hr5 r (keeps_get swF_keeps.1 hr), hr4 r (keeps_get sw1_keeps hr), hr3 r (keeps_get sw2_keeps hr),
      hr2 r (keeps_get sw4_keeps hr), hr1 r (keeps_get sw8_keeps hr)]
  · exact hm5.df.trans (hm4.df.trans (hm3.df.trans (hm2.df.trans hm1.df)))
  · exact (((hm1.kept_ro (stage_wf h)).trans (hm2.kept_ro (stage_wf h1))).trans
      (hm3.kept_ro (stage_wf h2))).trans ((hm4.kept_ro (stage_wf h3)).trans (hm5.kept_ro (stage_wf h4)))
  · have hwf4 := stage_wf h4
    have ho5' := (hm5.sameOutside_within hwf4 swF_keeps.2).mono fun a hx ↦ by
      obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hx
      have hr0 : (fcT.env d4).regions[0]? = some (rspOf d4, fcFrameBytes) := rfl
      simp only [sLim, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;>
      · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        show SFrameW (rspOf m) a
        simp only [SFrameW, FrameRange] at *
        rw [hs4] at h1 h2
        omega
    rw [hs1] at ho2; rw [hs2] at ho3; rw [hs3] at ho4
    refine (((ho1.trans ho2).trans ho3).trans ho4 |>.trans ho5').mono fun a ha ↦ ?_
    simp only [SFrameW, FrameRange] at ha ⊢
    omega

end

end ProverAsm.Witness.X64.Tramp.Fc
