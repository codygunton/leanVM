module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.ErrCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.ErrCuts
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Out
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: `KeccakInput`'s exit, `ReadsSpec`

From 9628 (`Mid`): the entry cut `Er` (`ErrKit.entry_at`), its walk `wEr` to `ExecError::new`'s
call (`ErrKit.err_call_at`, `KeccakInput`'s tag `9` at `848(%rsp)`), which returns to the error
exit 9637 (`ErrKit.err_out_here`): `ReadErr`. `reads_spec`: `ReadsSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEr := run code [] [] Er.i Er.S

public section

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (frameBytes regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (AtL zAt resErrAt climErrAt dirtyK)

/-- The call leaf's writes: the return slot, the fault. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 856, 864)]

theorem wEr_leaves : run code [] [] Er.i Er.S = some
    [⟨[], wEr.S0, .call execErrorNewLabel 9637⟩] := by
  rw [wEr]; rfl

/-- **The call**: the error at `528(%rsp)`, the fault at `848(%rsp)` holding `KeccakInput`'s tag
`9`; the path's dirty ranges the handler's writes, off the rows' tables. -/
theorem ok_callE :
    callOk2 [] [] (resErrAt 528) Er Ar 1 wEr.S0 limE (climErrAt 528) [] = true ∧
    writesWithin wEr.S0 limE = true ∧
    (Er.dirty ++ limE ++ climErrAt 528).all (covered [] (exOf [] (resErrAt 528)) Er Ar) = true ∧
    limE.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    wEr.S0.reg .rsp = some (.ptr 0 0) ∧ wEr.S0.reg .rdi = some (.ptr 0 ((528 + 8 : Nat) : Int)) ∧
    wEr.S0.reg .rcx = some (.ptr 0 ((848 + 8 : Nat) : Int)) ∧
    wEr.S0.reg .rsi = some (.var 31) ∧
    (∀ i < 4, findWrite 0 (848 + 8 + i) wEr.S0.mem = some (.lit 9, i)) ∧ dirtyK dlE = true := by
  decide +kernel

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **`KeccakInput`'s exit from 9628**, `ExecError::new`'s contract given. -/
theorem read_err (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S) :
    ReadErr ρ k c la hk ks := by
  intro mo tail b8 cap out x flags s m P M hrm
  have H := P.toOpPre
  obtain ⟨σ1, h1, tb1, A⟩ := M.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hrm
  have hg := CellsKit.gE_gh HZ 0
  have hprog : WordAt m.dmem (c.R + 88#64) 8 c.prog :=
    ErrKit.kept_word H M.toOpEnd (by decide) (by decide) (by decide) P.frameW.progW
  have hpc : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
    ErrKit.kept_word H M.toOpEnd (by decide) (by decide) (by decide) P.opLocals.pc32
  have hA := ErrKit.entry_at (k := k) HZ (xo := 1800) (x := 0) (ws := wsE)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
    (fun h ↦ absurd h (by decide)) (fun _ ↦ hprog) (fun _ ↦ hpc) (dl := dlE) (i := 9628)
    (ret := 9637) (regs := regsE) (fun p hp ↦ by
      simp only [regsE, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl))
    (fun _ h ↦ List.mem_append_right _ h) []
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wEr_leaves ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag, hdlK⟩ := ok_callE
  have hreg : (Er.envAt k (CellsKit.gE (zAt c σ1 h1 s tb1 m) 0) m).regions =
      [((zAt c σ1 h1 s tb1 m).R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have ht := CellsKit.tag_at (z := zAt c σ1 h1 s tb1 m) hm hreg (o := 848) (t := 9)
    (by decide) (by decide) htag
  refine (ErrKit.err_call_at (z := zAt c σ1 h1 s tb1 m) (Q := fun g ↦ g 17 = c.R - 8#64) hU hE HZ
    (A.errReads H P.readsOff)
    (A := Er) rfl rfl hA hg.base hg.prog M.df (fun _ _ ↦ rfl) (fun _ ↦ hg.base) hm hpc1 hok hlim
    hcov hlF hrsp hrdi hrcx hrsi (by decide) (by decide) (.inl (by decide)) (by decide)
    (by decide) ht).monoR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · exact .inl ⟨9637, List.mem_singleton_self _, hA2.pc,
      ErrKit.err_out_here H P.lanes A (fun h ↦ h) hdlK hA2 rfl trivial⟩
  · exact .inr hs

/-- **The reads** (`ReadsSpec`): the code placed at `k`, `over`'s, the pending counts'
`grow_one`'s and `ExecError::new`'s contracts given. -/
theorem reads_spec (hp : KOn ρ k c la) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S)
    (hE : ExecErrorNewE ρ c.rt c.S) : ReadsSpec ρ k c la hk ks :=
  reads_spec_of hp.toUnder hO hG (read_err hp hE)

end

#guard_axioms read_err
#guard_axioms reads_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
