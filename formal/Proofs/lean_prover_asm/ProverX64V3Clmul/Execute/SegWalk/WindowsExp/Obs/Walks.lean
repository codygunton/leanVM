module

public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Tests
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), to the windows' loop: the walks

One walk per cut (`Obs.Cuts`), the terms of its tests, and the edges' checks (`decide +kernel`);
`stop10592`, the panic of `start + width · count ≥ 193` (`.LBB520_1685`, a `core::panicking`
call), as `FieldLimbs.Obs.stop10582`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)
open ProverX64V3Clmul.Execute.SegWalk.Arith (stT)

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i, 10592] entry.i entry.S

sym_walk wAfterErr := run code jt [exitErr.i, own1.i] afterErr.i afterErr.S

sym_walk wOwn1 := run code jt [pgO.i, pg2.i, 9665] own1.i own1.S

sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S

sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S

sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S

sym_walk wOverR := run code jt [cell.i] overR.i overR.S

sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S

sym_walk wEv := run code jt [evR.i] ev.i ev.S

sym_walk wEvR := run code jt [evS.i] evR.i evR.S

sym_walk wEvS := run code jt [obs.i] evS.i evS.S

sym_walk wObs := run code jt [hintT.i] obs.i obs.S

sym_walk wHintT := run code jt [errB.i, cnt.i] hintT.i hintT.S

sym_walk wAfterHB := run code jt [errB.i, reHB.i] afterHB.i afterHB.S

sym_walk wReHB := run code jt [cnt.i] reHB.i reHB.S

sym_walk wCnt := run code jt [exitNext.i, headO.i] cnt.i cnt.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S

sym_walk wPanic := run code [] [] 10592 stT.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The cell's offset in its page, `32 (t mod 2^16)`, as `put`'s copies compute it. -/
abbrev offT : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The cell `fp + value` as the code computes it. -/
abbrev cellT : Sym := .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))

/-- The second own range's not-own flag in R14B (rustc's `setae`, `setb`, `orb`). -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r14)
    (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .r14)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
        (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The new ghosts at the page's slot (`PutKit.σPg`). -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

/-- To `own1`: the cell `fp + value`. -/
def σT : List (Nat × Sym) := [(33, rg wEntry.S1 .rbx)]

/-- The error's result words after `ExecError::new`, the call's range in the frame. -/
def errRes : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]
def errClim : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- A call's return slot and the fault's tag. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- The word's first two lanes stored at `48(%rsp)`. -/
def limL : List (Nat × Nat × Nat) := [(0, 56, 72)]

/-- The flag `abandoned`; the event's push. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- The slot's word read into ghosts `24`, `25`, `26` (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the first range's own cell: the page's pointer (ghost 48), the cell's offset (ghost 36). -/
def σO : List (Nat × Sym) := [(48, .load 2 0 8), (36, offT)]

/-- The new event's place and the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

/-- `pos.saturating_add(count)` as the code computes it (`addl`, `cmovb`). -/
def satS : Sym :=
  .ite (SBool.cmp .addC .W32 (.load 2 20 4) (.load 2 8 4)) (.lit 4294967295)
    (.bin .add .W32 (.load 2 20 4) (.load 2 8 4))

/-- The destination's offset `fp + off`: the stack run's base, the heap pointer's cell. -/
def offS : Sym := .bin .add .W64 (.var 55) (.load 2 28 4)

/-- To `cnt` from the hint: `count` (ghost 36), the stack's base (ghost 49). -/
def σCnt : List (Nat × Sym) := [(36, .load 2 20 4), (49, offS)]

/-- To `afterHB`: `pos.saturating_add(count)` (ghost 35). -/
def σHB : List (Nat × Sym) := [(35, satS)]

/-- The bits' base at `144(%rsp)`. -/
def limBB : List (Nat × Nat × Nat) := [(0, 152, 160)]

/-- `heap_base`'s fault copied to `848(%rsp)`, its base to `812`. -/
def limHBE : List (Nat × Nat × Nat) := [(0, 856, 920), (0, 820, 824)]

/-- The bits' fault: the error's tail copied to `528(%rsp)`. -/
def limErrB : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 608)]

/-- `count` at `160(%rsp)`; the bits' base at `812`; the window's index at `24`. -/
def limX : List (Nat × Nat × Nat) := [(0, 820, 824), (0, 168, 172)]
def limH : List (Nat × Nat × Nat) := [(0, 168, 172), (0, 32, 40)]

end

public section

/-! ## The panic of `start + width · count ≥ 193` -/

theorem panic_walk : ∃ l S' j, l ∈ stopEntries ∧
    run code [] [] 10592 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [stopEntries], wPanic⟩

/-- **The panic of `start + width · count ≥ 193`**: at `.LBB520_1685`, with the 8 bytes below RSP
data memory that does not wrap around, the machine reaches the stop entry. -/
theorem stop10592 [Host] {k : Nat} (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + 10592)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := panic_walk
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, stT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stT] at hp)
      (fun p hp ↦ by simp [stT] at hp) (fun p hp ↦ by simp [stT] at hp)
      (fun w hw ↦ by simp [stT] at hw) (fun p hp ↦ by simp [stT] at hp)
    simp only [stT, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ ⟨l, hl, hl'.2.2.1⟩

/-! ## The entry -/

theorem ok_entryPanic : wEntry.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_entryOwn : edgeOk2 σT entry own1 2 wEntry.S1 [] = true ∧
    entry.dirty.all (covered σT [] entry own1) = true := by
  decide +kernel

theorem ok_entry_rbx : rg wEntry.S1 .rbx = cellT := by decide +kernel

theorem ok_entryErr : callOk2 [] [] errRes entry afterErr 2 wEntry.S2 limErr errClim [] = true ∧
    writesWithin wEntry.S2 limErr = true ∧
    (entry.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) entry afterErr) = true ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S2.reg .rcx = some (.ptr 0 536) ∧ wEntry.S2.reg .rsi = some (.var 56) := by
  decide +kernel

theorem ok_entryErr_tag : ∀ i < 4, findWrite 0 (536 + i) wEntry.S2.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_afterErr : edgeOk2 [] afterErr exitErr 2 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-! ## The own test and the slot -/

theorem ok_own1Pg2 : edgeOk2 (σPg (rg wOwn1.S1 .r14) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx))
      own1 pg2 2 wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .r14) (rg wOwn1.S1 .rax)
      (rg wOwn1.S1 .rcx)) [] own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offT ∧
    rg wOwn1.S1 .rcx = .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16) := by decide +kernel

theorem ok_own1PgO : edgeOk2 (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] =
      true ∧
    own1.dirty.all (covered (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16) := by decide +kernel

theorem ok_own1Over : callOk2 [(34, rg wOwn1.S2 .r14)] [(.rax, 22)] [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧
    writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .r14)] (exOf [(.rax, 22)] []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_own1Flag : rg wOwn1.S1 .r14 = flagE ∧ rg wOwn1.S2 .r14 = flagE := by decide +kernel

theorem ok_own1Panic : wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

/-! ## The slot's cell -/

theorem ok_pgOCellO : edgeOk2 ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) pgO cellO 2 wPgO.S0
      [] = true ∧
    pgO.dirty.all (covered ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) [] pgO cellO) =
      true ∧
    cellO.aliases = [(.bin .add .W64 (.var 48) (.var 36), 2, 0)] := by decide +kernel

theorem ok_overRCell : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by decide +kernel

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S1 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cellO obs) = true := by decide +kernel

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S0 (limL ++ limAb) = true ∧
    (dirtyRs ++ (limL ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by decide +kernel

/-! ## The cell's state -/

theorem ok_cellKeep : edgeOk2 σW cell obs 2 wCell.S0 limL = true ∧
    edgeOk2 σW cell obs 2 wCell.S1 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cell obs) = true := by decide +kernel

theorem ok_cellAb : edgeOk2 σW cell obs 2 wCell.S2 (limL ++ limAb) = true ∧
    edgeOk2 σW cell obs 2 wCell.S5 (limL ++ limAb) = true ∧
    (dirtyRs ++ (limL ++ limAb)).all (covered σW [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S5.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_cellEv : edgeOk2 σW cell ev 2 wCell.S0 limL = true ∧
    edgeOk2 σW cell ev 2 wCell.S3 limL = true ∧ edgeOk2 σW cell ev 2 wCell.S4 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cell ev) = true := by decide +kernel

/-! ## The event -/

theorem ok_evRoom : edgeOk2 [(38, .load 1 16 8)] ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered [(38, .load 1 16 8)] [] ev evR) = true := by decide +kernel

theorem ok_evGrow : callOk2 [(38, .load 1 16 8)] [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] ev evR) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by decide +kernel

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

/-! ## The bits' base -/

theorem ok_obsHintT : edgeOk2 [] obs hintT 2 wObs.S0 [] = true ∧
    obs.dirty.all (covered [] [] obs hintT) = true := by decide +kernel

theorem ok_hintTErr : edgeOk2 ObsKit.σOom hintT errB 2 wHintT.S0 limBB = true ∧
    edgeOk2 ObsKit.σOom hintT errB 2 wHintT.S2 [] = true ∧
    (hintT.dirty ++ limBB).all (covered ObsKit.σOom [] hintT errB) = true := by decide +kernel

theorem ok_hintTCnt : edgeOk2 σCnt hintT cnt 2 wHintT.S1 limBB = true ∧
    (hintT.dirty ++ limBB).all (covered σCnt [] hintT cnt) = true := by decide +kernel

theorem ok_hintTHB : callOk2 σHB [] ObsKit.resHB hintT afterHB 2 wHintT.S3 limCall
      ObsKit.climHB [] = true ∧ writesWithin wHintT.S3 limCall = true ∧
    (hintT.dirty ++ limCall ++ ObsKit.climHB).all
      (covered σHB (exOf [] ObsKit.resHB) hintT afterHB) = true ∧
    wHintT.S3.reg .rsp = some (.ptr 0 0) ∧ wHintT.S3.reg .rdi = some (.ptr 0 200) ∧
    wHintT.S3.reg .rsi = some (.ptr 1 0) ∧ wHintT.S3.reg .rdx = some offS := by
  decide +kernel

theorem ok_HBErr : edgeOk2 ObsKit.σHBF afterHB errB 2 wAfterHB.S0 limHBE = true ∧
    (afterHB.dirty ++ limHBE).all (covered ObsKit.σHBF [] afterHB errB) = true := by
  decide +kernel

theorem ok_HBRun : edgeOk2 ObsKit.σOom afterHB errB 2 wAfterHB.S1 limBB = true ∧
    (afterHB.dirty ++ limBB).all (covered ObsKit.σOom [] afterHB errB) = true := by
  decide +kernel

theorem ok_HBRe : edgeOk2 ObsKit.σBR afterHB reHB 2 wAfterHB.S2 limBB = true ∧
    (afterHB.dirty ++ limBB).all (covered ObsKit.σBR [] afterHB reHB) = true := by
  decide +kernel

theorem ok_reCnt : edgeOk2 [(36, .load 2 20 4)] reHB cnt 2 wReHB.S0 [] = true ∧
    reHB.dirty.all (covered [(36, .load 2 20 4)] [] reHB cnt) = true := by decide +kernel

theorem ok_cntX : edgeOk2 [] cnt exitNext 2 wCnt.S0 limX = true ∧
    (cnt.dirty ++ limX).all (covered [] [] cnt exitNext) = true := by decide +kernel

theorem ok_cntH : edgeOk2 [] cnt headO 2 wCnt.S1 limH = true ∧
    (cnt.dirty ++ limH).all (covered [] [] cnt headO) = true := by decide +kernel

theorem ok_errB : callOk2 [] [] errRes errB afterErrB 2 wErrB.S0 limErrB errClim [] = true ∧
    writesWithin wErrB.S0 limErrB = true ∧
    (errB.dirty ++ limErrB ++ errClim).all (covered [] (exOf [] errRes) errB afterErrB) = true ∧
    wErrB.S0.reg .rsp = some (.ptr 0 0) ∧ wErrB.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrB.S0.reg .rcx = some (.ptr 0 536) ∧ wErrB.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrB.S0.mem = some (.un .trunc .W32 (.var 49), i)) := by
  decide +kernel

theorem ok_afterErrB : edgeOk2 [] afterErrB exitErrB 2 wAfterErrB.S0 [] = true ∧
    afterErrB.dirty.all (covered [] [] afterErrB exitErrB) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs
