module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.StepK
public import ProverX64V3Clmul.Shim.ProgramNew.StopFail
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Program::new`'s IV phase: the block freed, `bytecode.blocks` allocated

At `kh`, `free` of the IV's input (`kh_fr`); at `fr`, `__rust_alloc(24 nBlk, 8)` for
`bytecode.blocks`' buffer (`fr_a2`); at `a2`, a null buffer ends at `raw_vec::handle_error`, else
the first block's cut, `chunk` with `PChunk 0` (`a2_chunk`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wKh := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts kh.i kh.S

sym_walk wFr := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts fr.i fr.S

sym_walk wA2 := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts a2.i a2.S

/-- `nBlk n`, as the code computes it: `(n + 1023) >> 10`. -/
def nBlkS : Sym := .bin .shr .W64 (.bin .add .W64 (.lit 1023) (.var 30)) (.lit 10)

/-- `fr`'s edge: `nBlk n` at `224(%rsp)`. -/
def σFr : List (Nat × Sym) := [(64, nBlkS)]

/-- `a2`'s edge to `chunk`: no block pushed, `16 n` words left from the stacked buffer, `3 n` at
`24(%rsp)`. -/
def σA2 : List (Nat × Sym) := [(66, .lit 0), (67, .var 40), (68, .var 31), (70, .var 41)]

theorem shr10 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 10) = x >>> 10 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- **`nBlk n`, as the code computes it.** -/
theorem nBlk_code {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 57) :
    BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 1023) x) (BitVec.ofNat 64 10) =
      BitVec.ofNat 64 (nBlk n) := by
  rw [shr10, add64, hx, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), nBlk_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The buffer's bytes, as the code computes them**: `24 nBlk`. -/
theorem blkBytes_code {X : BitVec 64} {k : Nat} (hX : X = BitVec.ofNat 64 k) (hk : k < 2 ^ 48) :
    (BinOp.apply .add .W64 (BinOp.apply .mul .W64 X (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 X (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat =
      24 * k := by
  rw [mul64, mul64, add64, hX, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `bytecode.blocks`' blocks, none pushed. -/
theorem bytecodeBlocks_zero (d : DataMem) {cap : Nat} (hc : cap ≠ 0) (p : BitVec 64) :
    bytecodeBlocks d cap p.toNat 0 = [(p, 24 * cap)] := by
  simp [bytecodeBlocks, arrayBlocks, vecBlock, hc]

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **`kh`'s step**: the IV's input freed, at `fr`. -/
theorem kh_fr (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hfree : FreeSpec rt Sc)
    (hS : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S kh (PKh rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S fr (PFr rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hG, h73, ⟨hdf0, σ1, hB⟩, hiv⟩ := hA.p
  have hib : ib r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hsb : sb r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  have hibF : ∀ i < 9 + 128 * r.prog.length, Fresh r.σ0 r.m0 (g 73 + BitVec.ofNat 64 i) :=
    (hB.2.2.2.2.1.2 _ (show ib r g ∈ [sb r g, ib r g] by simp)).2.2
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wKh ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_call hA (by decide) hm (by decide +kernel)
  have hso1 := leaf_stack hpre (by omega) hA (by decide) hm (by decide +kernel)
  have hB1 : RtB True rt r.σ0 r.m0 [sb r g, ib r g] σ1 st1.data :=
    RtB.write hpre hB hso1 hk1 (ws := []) (fun _ h => .inl h) (by simp)
  obtain ⟨-, hnwI, -, -, -, -⟩ := hB1.1.2.1.1.2.2 _ hib
  obtain ⟨-, hnwS, -, -, -, -⟩ := hB1.1.2.1.1.2.2 _ hsb
  have hap : Apart (g 31) (128 * r.prog.length) (g 73) (9 + 128 * r.prog.length) :=
    pairwise_apart hB1.1.2.1.1.2.1 hsb hib fun he => by
      have := congrArg Prod.snd he
      simp only at this
      omega
  have hrdi : reg st1.data .rdi = g 73 := hm.regs .rdi (.var 73) rfl
  have hPc : FreePre rt Sc σ1 (9 + 128 * r.prog.length) st1.data ∧ CallRule st1.data :=
    ⟨freePre_live (rtPre_call hpre hS hB1.1 hk0 hrsp)
      (by rw [show st1.data.regs.get64 .rdi = g 73 from hrdi]; exact hib) fun i hi h =>
        live_off_stack hpre hB1.2.2.2.2.2.1 hib hi (scratch_call hpre hS hrsp (show scratchRet _ _ (g 73 + _) by rw [← hrdi]; exact h)),
      (by call_rule hm.df.trans hdf0)⟩
  refine Eventually.mono (At2.call (B := fr) (P' := PFr rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
    (hfree σ1 (9 + 128 * r.prog.length)) hPc rfl (σ := []) (res := []) (resM := []) (p := 11)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ InRange (g 73) (9 + 128 * r.prog.length) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨σ2, hpost, hhq⟩, hdf2⟩
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd (hrdi.symm.trans h0) h73
  rw [hrdi] at hpost hl
  have hGF : ∀ a, InRange (g 73) (9 + 128 * r.prog.length) a → Fresh r.σ0 r.m0 a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := inRange_cases hnwI h
    exact hibF i hi
  have hB2 := RtB.free hpre hS (nb := [sb r g]) hB1 hk0 hrsp hpost hl hhq
  have hsbk := live_kept_post hpre hS hB1.1 hB1.2.2.2.2.2.1 hrsp hpost hsb fun i hi h =>
    not_inRange_of_apart hnwS hnwI hap hi h
  refine ⟨rt_callEff hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost hGF,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    (hG.frame fun i hi => (hsbk i hi).trans
      (live_kept_write hpre hB.2.2.2.2.2.1 hsb hso1 (fun _ h => h) i hi)), ⟨hdf2, σ2, hB2⟩, hiv⟩

/-- **`fr`'s step**: `bytecode.blocks`' buffer allocated, at `a2`. -/
theorem fr_a2 (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hra : RustAllocSpec rt Sc)
    (hS : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S fr (PFr rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S a2 (PA2 rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hG, ⟨hdf0, σ1, hB⟩, hiv⟩ := hA.p
  have hn0 := hG.2.1
  have hn57 := hG.2.2.1
  have h30 := hG.2.2.2.1
  have hsb : sb r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wFr ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_call hA (by decide) hm (by decide +kernel)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by decide +kernel)
  have hstk : ∀ a, InLim (fr.envAt r.k g st.data) [(0, 0, fsz)] a → scratchRet r.m0 S a :=
    fun a ha => lim_stack hpre (by omega) hA (by decide) (by decide) ha
  have hB1 : RtB True rt r.σ0 r.m0 [sb r g] σ1 st1.data :=
    RtB.write hpre hB hso1 hk1 (ws := []) (fun a ha => .inl (hstk a ha)) (by simp)
  have hG1 : IvG r g st1.data :=
    hG.frame (live_kept_write hpre hB.2.2.2.2.2.1 hsb hso1 hstk)
  have hX := nBlk_code h30 hn57
  have hk48 : nBlk r.prog.length < 2 ^ 48 := by rw [nBlk_eq]; omega
  have hN : (reg st1.data .rdi).toNat = 24 * nBlk r.prog.length := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ rfl]
    exact blkBytes_code hX hk48
  have hPc : RtPre rt Sc σ1 st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨rtPre_call hpre hS hB1.1 hk0 hrsp, by rw [hN]; have := nBlk_pos hn0; omega,
      ⟨3, by rw [show reg st1.data .rsi = BitVec.ofNat 64 8 from hm.regs .rsi (.lit 8) rfl]; rfl⟩,
      (by call_rule hm.df.trans hdf0)⟩
  refine Eventually.mono (At2.call (B := a2) (P' := PA2 rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
    (hra σ1) hPc rfl (σ := σFr) (res := [(.rax, 65)]) (resM := []) (p := 11)
    (lim := [(0, 0, fsz)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨σ2, hal⟩, hdf2⟩
  have hpost := hal.1
  have hG2 : IvG r g st2.data :=
    hG1.frame (live_kept_post hpre hS hB1.1 hB1.2.2.2.2.2.1 hrsp hpost hsb fun _ _ h => h)
  refine ⟨rt_callEff hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost.toFree (fun _ h => h.elim),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 65)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), hG2,
    hiv.ghosts fun j hj => by interval_cases j <;> rfl, hX, ?_⟩
  rcases hal.2.1 with ⟨h0, hl, hrf⟩ | ⟨h0, hH, -, hl⟩
  · exact .inl ⟨h0, ⟨hdf2, σ2, RtB.null hpre hS hB1 hk0 hrsp hpost hl hal.2.2⟩, hrf⟩
  · rw [hN] at hH hl
    exact .inr ⟨h0, hdf2, σ2, (RtB.alloc hpre hS hB1 hk0 hrsp hpost hH
      (by have := nBlk_pos hn0; omega) hl hal.2.2).1⟩

/-- **At `a2`**: a null buffer ends at `raw_vec::handle_error`; else the first block, `chunk` with
`PChunk 0`. -/
theorem a2_chunk (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hS : fsz ≤ S)
    (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S a2 (PA2 rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => PnStop st' ∨ r.In S chunk (PChunk rt r 0) st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hG, hiv, h64, hcase⟩ := hA.p
  have hn0 := hG.2.1
  have hn57 := hG.2.2.1
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wA2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (herr_fail hp hA (region0 (by decide)) (by decide) hm rfl (lit_ne hm (n := 8) (by decide +kernel) (by decide)) hpc (hcase.elim (·.2.2) fun h => absurd (by simpa [SBool.eval, Sym.eval, eq64, and64] using hc.1 : g 65 = 0) h.1)).mono
      fun _ h => .inl (.of_fail h)
  · have hc1 : (BinOp.apply .and .W64 (g 65) (g 65) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g 65 ≠ 0#64 := by simpa [and64] using hc1
    obtain ⟨-, hdf, σ, hB⟩ := hcase.resolve_left fun h => h0 h.1
    have hsb : sb r g ∈ σ.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by decide +kernel)
    have hstk : ∀ a, InLim (a2.envAt r.k g st.data) [(0, 0, fsz)] a → scratchRet r.m0 S a :=
      fun a ha => lim_stack hpre (by omega) hA (by decide) (by decide) ha
    have hB' := RtB.write hpre hB hso hk (ws := []) (fun a ha => .inl (hstk a ha)) (by simp)
    have hG' : IvG r g st'.data := hG.frame (live_kept_write hpre hB.2.2.2.2.2.1 hsb hso hstk)
    obtain ⟨hok, -, -, -, h36, h40, -, hw, hal⟩ := hG'
    have hnb := nBlk_pos hn0
    have hblocks : (g 31, 128 * r.prog.length) :: bytecodeBlocks st'.data.dmem (nBlk r.prog.length)
        (g 65).toNat 0 ++ [] = [sb r g, (g 65, 24 * nBlk r.prog.length)] := by
      rw [bytecodeBlocks_zero _ (by omega), List.append_nil]
    refine .done _ (.inr ⟨_, hA.next (B := chunk) hm hpc (σ := σA2) (p := 11) (lim := [(0, 0, fsz)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
        (by decide +kernel) h)) .inr) ?_⟩)
    refine ⟨⟨hok, hn0, hn57, hal, h40, h36, h64, rfl, hiv.ghosts fun j hj => by interval_cases j <;> rfl, hw, ⟨Nat.zero_le _, by rw [nBlk_eq]; omega,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_⟩, hnb, ?_, ?_⟩
    · show RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) :: bytecodeBlocks st'.data.dmem
        (nBlk r.prog.length) (g 65).toNat 0 ++ []) st'.data
      rw [hblocks]
      exact ⟨hm.df.trans hdf, σ, hB'⟩
    · show g 40 = _
      rw [h40, Nat.mul_zero, Nat.sub_zero]
    · show g 31 = g 31 + _
      rw [Nat.mul_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
