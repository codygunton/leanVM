module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.MissWalks
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken.After
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the logarithms' misses

A miss (`jumpD`'s 10066, `jumpF`'s 10111) runs under `After`, after `row(4)`: `ErrCall`'s path
with `fb = 32`, the walk's tag `3` (`NotAGPower`) at `528(%rsp)`, then the jump to the error exit
9580. The path runs at the context `zctx` of `After`'s machine; what `ExecError::new` reads there
comes from the handler's entry across the run, off the rows' blocks (`ReadsOff`,
`PieceCore.errReads_op`), and the exit's `OpErrOut` from the run (`ErrCall.opErrOut_of_op`).

- `miss_spec`: `MissSpec` from a miss's walks; `missD_spec`, `missF_spec` the two.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- **A miss's path** from its entry `i` under `After`: the walk from `entry 32 i ret` to the call
of `ExecError::new` (`CallOk`, the tag `3` it stores at `528(%rsp)`), the exit's walk (`ExitOk`),
what `ExecError::new` reads off the rows' blocks (`ReadsOff`): `MissSpec`. -/
theorem miss_spec (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S)
    (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) {i ret : Nat} {jt : List (Nat × Nat)}
    {cs : List (SBool × Bool)} {S : SState}
    (hw : run code jt [] (ErrCall.entry 32 i ret).i (ErrCall.entry 32 i ret).S =
      some [⟨cs, S, .call execErrorNewLabel ret⟩])
    (hok : ErrCall.CallOk 32 i ret 528 S)
    (htag : ∀ j < 4, findWrite 0 (536 + j) S.mem = some (.lit 3, j))
    (hX : ErrCall.ExitOk 32 ret 9580) : MissSpec E k c i := by
  intro s m H hr hroom A
  obtain ⟨σ', h', tb', rs', hs, hra, hOn, hFr, hlk, hro, -⟩ := A.step
  set z : HCtx := ErrCall.zctx c σ' h' s tb' m with hz
  have HZ : HFrame z := ⟨A.rsp, hOn, A.align, hFr, hlk, ownPaged_of_own H.ownPaged A.own⟩
  have hA := ErrCall.entry_at (k := k) (fb := 32) (i := i) (ret := ret) HZ A.df A.progW (A.pcW H)
  have hIz : HIn E z := hI.of_rowStep hRd hs hr hroom
  refine At2.walkE hR hp hA (hIz.cut hR ((CellsKit.regions_rs' rfl).trans (by rw [(ErrCall.gZ_gh HZ).base])) _) hw ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  -- The tag `3` the walk stores at `528(%rsp)`.
  have hreg : ((ErrCall.entry 32 i ret).envAt k (ErrCall.gZ z) m).regions =
      [(z.R - 8#64, CellsKit.frameBytes + 8)] := by
    rw [CellsKit.regions_rs (k := k) rfl, (ErrCall.gZ_gh HZ).base]
  have htag1 := CellsKit.tag_at (z := z) (o := 528) hm hreg (by decide) (by decide) htag
  refine (ErrCall.err_call (z := z) hR hF hIz hE HZ (H.toPieceCore.errReads_op hRd hs) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA hok hm hpc1 htag1).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hst
  · refine (ErrCall.err_exit (z := z) hR hIz hp HZ hX hA2).monoR fun st3 ⟨hpc3, hO3⟩ ↦ .inl ⟨hpc3,
      ErrCall.opErrOut_of_op H (fun p h ↦ dirty_fw H le_rfl h) (fun p h ↦ ErrCall.dirty_lt le_rfl h)
        A.toOpEnd hs hra hOn hFr hlk ⟨hro.seg, hro.empty, hro.table, hro.stack⟩ A.own hO3.rsp
        hO3.df hO3.r15 hO3.body hO3.same trivial⟩
  · exact .done _ (.inr hst)

/-- **`jumpD`'s miss** (10066). -/
theorem missD_spec (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S)
    (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) : MissSpec E k c 10066 :=
  miss_spec hp hR hF hI hE hRd Tail.wMD Tail.ok_MD Tail.ok_MD_tag Tail.exitD

/-- **`jumpF`'s miss** (10111). -/
theorem missF_spec (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S)
    (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) : MissSpec E k c 10111 :=
  miss_spec hp hR hF hI hE hRd Tail.wMF Tail.ok_MF Tail.ok_MF_tag Tail.exitF

end

#guard_axioms miss_spec
#guard_axioms missD_spec
#guard_axioms missF_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
