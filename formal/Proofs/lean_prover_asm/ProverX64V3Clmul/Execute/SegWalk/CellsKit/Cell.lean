module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Exit
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): one cell

`cell_at(fp, o)?` from a cut `A` of a piece: the walk from `A` tests the cell `v = fp + o`
against `MAX_CELLS` (`cellLt`); below, its leaf is at the next cut `B` (`next_rs`); past it, the
walk calls `ExecError::new` (`err_call`), whose niche test goes to the error exit `e`
(`niche_exit`, `err_exit`).

- `cell_core`: over the piece's entry `z : HCtx` (`HFrame`, `ErrReads`), the exit as `err_exit`
  leaves it, for a piece inside a handler;
- `cell_step`: at the handler's entry (`OpPre c`), the exit as `OpErrOut` (`op_err_out`);
- `op_entry`, `op_vars`: a handler's entry as a piece's (ghost 33 the op's word at `8`'s high
  `u32`, `48(%rsp)`), and the ghosts of the op's three `u32`s at a cut.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody outOfMemoryTag)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {E : RunCfg} {k : Nat}

omit [Host] in
/-- The regions of a cut over `rs`. -/
theorem regions_rs' {A : Cut2} (h : A.rs = rs) {g : Nat → BitVec 64} : A.regions g = [(g 17, frameBytes + 8)] := by
  simp [Cut.regions, h, rs]

/-- **One cell, over the piece's entry `z`**: from `A` (`PF`), the cell's walk `hw` (its test
`cellLt s` with `s` the cell `v`; below, at `B`; past, `ExecError::new` back at `ret`), the walk
after the call `hwE` (the exit `e`, the niche's fall-through), the leaves' checks (`EdgeOk`,
`CallOk`, `ExitOk`): `R` holds if it does below `MAX_CELLS` at `B`, past it at the exit
(`err_exit`'s facts), and at a stop entry. -/
theorem cell_core (hp : Placed code k) {z : HCtx} (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hE : ExecErrorNewE E z.rt z.S)
    (H : HFrame z) (hrd : ErrReads z) {cw : List (Nat × Nat)} (hcw : cwOk cw = true)
    {x : Nat} {A B : Cut2} (hArs : A.rs = rs) (hAborn : A.born = []) (hBrs : B.rs = rs)
    (hal : B.aliases = []) (hbd : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH A (PF z x cw) g st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {s : Sym} {cs0 cs1 : List (SBool × Bool)}
    {S0 S1 : SState} {j ret : Nat}
    (hw : run code jt cuts A.i A.S = some [⟨(cellLt s, true) :: cs0, S0, .at j⟩,
      ⟨(cellLt s, false) :: cs1, S1, .call execErrorNewLabel ret⟩])
    (hBi : B.i = j) (hret : A.ret = ret) {v : Nat}
    (hv : s.eval (A.envAt k g st.data) = BitVec.ofNat 64 v) (hvl : v < 2 ^ 64)
    {limB : List (Nat × Nat × Nat)} (hokB : EdgeOk cw A B S0 limB)
    {dl : List (Nat × Nat × Nat)} {limE : List (Nat × Nat × Nat)} (hokE : CallOk dl A ret S1 limE)
    {jt' : List (Nat × Nat)} {cuts' : List Nat} {cs2 cs3 : List (SBool × Bool)} {S2 S3 : SState}
    {e j3 : Nat}
    (hwE : run code jt' cuts' ret (afterErr dl ret).S = some [⟨cs2, S2, .at e⟩,
      ⟨(niche, false) :: cs3, S3, .at j3⟩])
    {limX : List (Nat × Nat × Nat)} {slot : Nat} {src : ErrSrc}
    (hokX : ExitOk dl ret e S2 limX slot src) (hslot : slot + 8 ≤ 192)
    {R : MachineState → Prop}
    (ok : v < maxCells → ∀ st', st'.pc = Host.addrOf (k + B.i) →
      At2 k z.m0 8 (Out z) NoH B (PF z x cw) (gOf [] (A.envAt k g st.data)) st' →
        Eventually E.tr R st')
    (err : ¬ v < maxCells → ∀ st' g', st'.pc = Host.addrOf (k + e) →
      At2 k z.m0 8 (Out z) NoH (exitErr dl e) (fun g d ↦ Gh z x g ∧ d.df = false) g' st' →
      ErrBody z outOfMemoryTag st'.data → src.Holds z.R st'.data →
        Eventually E.tr R st')
    (stop : ∀ st', E.Stp st' → Eventually E.tr R st') :
    Eventually E.tr R st := by
  have hmc : maxCells = 268435456 := rfl
  subst hBi hret
  refine At2.walkE hR hp hA (hI.cut hR ((regions_rs' hArs).trans (by rw [hA.p.1.base])) _) hw ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- below `MAX_CELLS`: at `B`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (cellLt s).eval (A.envAt k g st.data) = true := hc.1
    rw [cellLt_eval hv hvl] at h0
    exact ok (by rw [hmc]; exact of_decide_eq_true h0) st1 hpc
      (next_rs H hcw hArs hBrs hal hbd hA hm hpc hokB)
  · -- past it: `ExecError::new`, the error exit
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (cellLt s).eval (A.envAt k g st.data) = false := hc.1
    rw [cellLt_eval hv hvl] at h0
    have hge : ¬ v < maxCells := by rw [hmc]; exact of_decide_eq_false h0
    refine (err_call hR hE hF hI H hrd hcw hArs hAborn hA hm hpc hokE).bindR fun st2 h2 ↦ ?_
    rcases h2 with hE2 | hs
    · refine At2.walkE hR hp hE2 (hI.cut hR ((regions_rs' rfl).trans (by rw [hE2.p.1.base])) _) hwE ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, -, hpc⟩ := hl
        obtain ⟨hX, hb, hR⟩ := err_exit H hE2 hm hpc hokX hslot
        exact err hge st3 _ hpc hX hb hR
      · exact (niche_exit hE2 hl.2.1.1).elim
    · exact stop st2 hs

/-- **One cell, at the handler's entry** (`OpPre c`): `cell_core`, the error exit `e` ending the
handler with `OpErrOut` for its writes `fwl` (`dirtyOk`, `exitSrc`). -/
theorem cell_step (hp : Placed code k) {c : OpCtx} (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S)
    (H : OpPre c) {cw : List (Nat × Nat)} (hcw : cwOk cw = true)
    {x : Nat} {A B : Cut2} (hArs : A.rs = rs) (hAborn : A.born = []) (hBrs : B.rs = rs)
    (hal : B.aliases = []) (hbd : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH A (PF c.toHCtx x cw) g st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {s : Sym} {cs0 cs1 : List (SBool × Bool)}
    {S0 S1 : SState} {j ret : Nat}
    (hw : run code jt cuts A.i A.S = some [⟨(cellLt s, true) :: cs0, S0, .at j⟩,
      ⟨(cellLt s, false) :: cs1, S1, .call execErrorNewLabel ret⟩])
    (hBi : B.i = j) (hret : A.ret = ret) {v : Nat}
    (hv : s.eval (A.envAt k g st.data) = BitVec.ofNat 64 v) (hvl : v < 2 ^ 64)
    {limB : List (Nat × Nat × Nat)} (hokB : EdgeOk cw A B S0 limB)
    {dl : List (Nat × Nat × Nat)} {limE : List (Nat × Nat × Nat)} (hokE : CallOk dl A ret S1 limE)
    {jt' : List (Nat × Nat)} {cuts' : List Nat} {cs2 cs3 : List (SBool × Bool)} {S2 S3 : SState}
    {e j3 : Nat}
    (hwE : run code jt' cuts' ret (afterErr dl ret).S = some [⟨cs2, S2, .at e⟩,
      ⟨(niche, false) :: cs3, S3, .at j3⟩])
    {limX : List (Nat × Nat × Nat)} {slot : Nat} {src : ErrSrc}
    (hokX : ExitOk dl ret e S2 limX slot src) (hslot : slot + 8 ≤ 192)
    {fwl : List (Nat × Nat)} (hdl : dirtyOk dl fwl = true) (hsrc : exitSrc e = some src)
    {R : MachineState → Prop}
    (ok : v < maxCells → ∀ st', st'.pc = Host.addrOf (k + B.i) →
      At2 k c.m0 8 (Out c.toHCtx) NoH B (PF c.toHCtx x cw) (gOf [] (A.envAt k g st.data)) st' →
        Eventually E.tr R st')
    (err : ¬ v < maxCells → ∀ st', st'.pc = Host.addrOf (k + e) →
      OpErrOut c (frameW c fwl) (faultTag .outOfMemory) e st'.data →
        Eventually E.tr R st')
    (stop : ∀ st', E.Stp st' → Eventually E.tr R st') :
    Eventually E.tr R st :=
  cell_core hp hR hF hI hE H.toHFrame (HCore.errReads H.toHCore) hcw hArs hAborn hBrs hal hbd hA hw hBi
    hret hv hvl hokB hokE hwE hokX hslot ok
    (fun hge st' _ hpc hX hb hR ↦ err hge st' hpc (op_err_out H hdl hsrc hX hb hR)) stop

/-- **A handler's entry is at a cut of `mkCut`** over the loop's locals and `48(%rsp)` (ghost 33,
`hiOf c`). -/
theorem op_entry {c : OpCtx} (H : OpPre c) {dl : List (Nat × Nat × Nat)} {i ret : Nat}
    {regs : List (Reg64 × Sym)} {ws : List Write}
    (hregs : ∀ p ∈ regs, p = (.rsp, .ptr 0 8) ∨ p.2 = .var p.1.idx)
    (hws : ∀ w ∈ ws, w ∈ knownWords 48) (cw : List (Nat × Nat)) :
    At2 k c.m0 8 (Out c.toHCtx) NoH (mkCut dl i regs ws ret) (PF c.toHCtx (hiOf c) cw)
      (gE c.toHCtx (hiOf c)) ⟨c.m0, Host.addrOf (k + i)⟩ :=
  entry_at H.toHFrame H.locals (fun _ ↦ H.regs.hi) hregs hws cw

/-- **The op's three `u32`s at a cut**: `fp` (ghost 30), R8 the `u32` at `4`, R13 the word at
`8`, ghost 33 the `u32` at `12`. -/
theorem op_vars {c : OpCtx} (H : OpPre c) {a c' : Nat} (ha : opWord c 4 4 = a)
    (hc : opWord c 12 4 = c') {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c.toHCtx (hiOf c) g) :
    (B.envAt k g st.data).vars 30 = BitVec.ofNat 64 c.fp ∧
      (B.envAt k g st.data).vars 8 = BitVec.ofNat 64 a ∧
      (B.envAt k g st.data).vars 13 = BitVec.ofNat 64 (opWord c 8 8) ∧
      (B.envAt k g st.data).vars 33 = BitVec.ofNat 64 c' := by
  refine ⟨hg.fp, var_reg hA .r8 (H.regs.r8.trans ha), var_reg hA .r13 H.regs.r13, ?_⟩
  show g 33 = _
  rw [hg.hi, hiOf, ← opWord_hi, hc]

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
