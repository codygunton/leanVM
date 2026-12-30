module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits.Run
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Contract
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64): its contract

`spec`: from the handler's entry (directive 347) under `HandlerPre`, the hint's fields (`HintAt`)
and the loop's locals (`HintLocals2`), `Spec` (`PutEach.HSpec` of `digitDecomposeExpM`), given its
callees' contracts and the hint's shape (`nbits < 81`, `digit_bits ≤ 64`). The page table's bounds
panics (9665, in the two observes and the loop's `put`) are dead: an own cell's page is one of the
`n` (`ownPaged_page_lt`, decision 14 (c)):

- the value's cell past `MAX_CELLS`: the error exit 9593 (`Obs.entry_run`);
- else the value's observe and `bounded_dlog` (`Obs.front_run`: `NotInK` 10190, `NotAGPower`
  10233), the start (`Start.start_run`: the start cell's `OutOfMemory` 9593, its observe, `NotInK`,
  `NotAGPower`), the digits' base (`Bits.bits_run`: 9580 on its fault, `ndigits = 0` to the next
  hint), the digit loop to the next hint (`Body.loop_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (bitsTag bitsOff)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (DHint fs startTag)
open LeanVM.Prover (Exec.BitsDest)
open ProverAsm.Model.Execute (cellAt inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value nbits ndigits digitBits start : Nat}
  {dst : Exec.BitsDest} {startCell : Option Nat}

/-- **`ObsKit`'s precondition** from the handler's, the loop's locals and the hint's fields. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value dst nbits ndigits digitBits start startCell) :
    ObsKit.OPre c 40 (fs ⟨value, dst, nbits, ndigits, digitBits, start, startCell⟩) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hv, hb, hn, hnd, hdb, hs, hsc⟩ := hh
    have ht : WordAt c.m0.dmem (c.q + 24#64) 4 (bitsTag dst) := by cases dst <;> exact hb.1
    have ho : WordAt c.m0.dmem (c.q + 28#64) 4 (bitsOff dst) := by
      have e : c.q + 28#64 = c.q + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
      rw [e]
      cases dst <;> exact hb.2
    have hst : WordAt c.m0.dmem (c.q + 32#64) 1 (startTag startCell) := by
      cases startCell with
      | none => exact hsc
      | some x => exact hsc.1
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hv, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hnd, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hdb, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ht, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ho, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hst, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

/-- **The start uses the room of one look at most.** -/
theorem startOf_room {fp st n r : Nat} {s s1 : SegMem GPow} (h : Room ρ s (n + 1) r) (hs : startOf fp start startCell s = .ok (st, s1)) : Room ρ s1 n r := by
  cases startCell with
  | none =>
    simp only [startOf, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
    exact hs.2 ▸ h.mono (Nat.le_succ n) (Nat.le_refl r)
  | some cs =>
    unfold startOf at hs
    rcases hc : cellAt fp cs with f | c
    · simp [hc, bind, Except.bind] at hs
    · rcases hk : inK (s.observe c).1.word with f | x
      · simp [hc, hk, bind, Except.bind] at hs
      · rcases hd : LeanVM.Prover.Exec.boundedDlog x 7 with _ | m
        · simp [hc, hk, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hs
        · simp [hc, hk, hd, bind, Except.bind, pure, Except.pure] at hs
          exact hs.2 ▸ h.uses (j := 0) (.observe s c)

/-- **`DigitDecomposeExp`'s contract**, its code placed at `k`: from its entry (directive 347),
`PutEach.HSpec` of `digitDecomposeExpM`. -/
theorem spec (hp : On ρ k c) (hroom : Room ρ c.s 4 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (hHB : HeapBaseE ρ c.rt c.S) (hcs : CacheSound c.s) (hD : BoundedDlogE ρ c.rt c.S) (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value dst nbits ndigits digitBits start startCell)
    (hnb : nbits < 81) (hdb : digitBits ≤ 64) :
    Spec ρ k c value dst nbits ndigits digitBits start startCell := by
  set y : DHint := ⟨value, dst, nbits, ndigits, digitBits, start, startCell⟩
  have HO := opre H hl2 hh
  have hsc : ∀ cs, y.startCell = some cs → WordAt c.m0.dmem (c.q + 36#64) 4 cs := by
    intro cs hcs
    have h7 := hh.2.2.2.2.2.2
    change startCell = some cs at hcs
    subst hcs
    exact h7.2
  refine ObsKit.hspec_of ((Obs.entry_run hp hE HO).bindR fun st h ↦ ?_)
  rcases h with ⟨hge, hpc, hEo, hR⟩ | ⟨ht, g, hA⟩ | hst
  · exact .done _ (.inr (.inl ⟨9593, by decide, hpc, _, _, c.s, dde_cell_err hge, rfl, hEo,
      fun _ ↦ hR⟩))
  · have T : Obs.TCtx ρ k c y :=
      ⟨hp, hE, hO, hG, hSp, hHB, hcs, hD, HO, ht, hnb, hdb, hsc, hroom⟩
    exact Obs.front_run T (fun _ h ↦ h)
      (fun n st hk hdl hn hS ↦ Start.start_run T (fun _ h ↦ h) hk hdl hn
        (fun st0 s1 st' hs hown hrows hst0 hB ↦
          Bits.bits_run T ((dde_afterN T.ht hk hdl).trans (afterN_start hs)) hown (startOf_room hroom.look hs) hrows hn
            hst0 hB) hS) hA
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp
