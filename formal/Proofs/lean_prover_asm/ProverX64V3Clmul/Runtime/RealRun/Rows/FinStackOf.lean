module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinState
public import ProverX64V3Clmul.Runtime.RealRun.BlocksOf
public import ProverX64V3Clmul.Runtime.RealRun.BuildArgsOf

/-!
# `FinPre`'s `stack`, from the checks of `stackParts`

`finOf Rc s` is the `F : FinG` that the checks of `FinState.lean` speak of, at the stop `s`: the words of the frame are those of the memory, the stacks are the row's choice (`sLib`, `sAp`, `sD`), the runtime's state is `Stop.σP`, `m0` the stop's
state with RSP at the entry's (`R + 2440`). The fields that the `stack` clauses do not read are chosen empty (`B0`, `A`, `fx`, `seg`, `tot`).

`stack_of`: if every part of `stackParts s` is true, `(finOf Rc s).FinStack`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL sortB getB lowR staticsR tlsR vtSlot itA partsR)

@[expose] public section

/-- The stop's machine state with RSP at `m0`'s: the entry's `R + 2440`. -/
noncomputable def m0Of (s : Stop) : MachineData := { s.data with regs := s.data.regs.set64 .rsp (R s + 2440#64) }

/-- `A`: the `RowSet` and the outputs' chunks as `RowSet::append` reads them (`FinState.lean`'s `hc0`, `cp0`, `vec`, ...); `Bs` the live blocks that hold them. -/
def asrcOf [Kraken.Labels] (s : Stop) : ASrc where
  start := st s
  hc0 := hc0 s
  c0 := c0 s
  cp0 := cp0 s
  op := seg s
  ol := ol s
  cp tb j := wb s (cpA s tb j)
  nc := nc s
  cl tb j c := wordVal s (vec s tb j c + 16#64) 8
  src tb j c := wb s (vec s tb j c + 8#64)
  Bs := Bs s (chunks s)

noncomputable def finOf [Kraken.Labels] (Rc : Rec) (s : Stop) : FinG where
  m0 := m0Of s
  S0 := S0
  R := R s
  T := s.threadCount
  p := s.pool
  wp := s.workers
  cell := s.workerIdCell
  tbs := s.tbs
  off := scratchOff
  lines := s.scratches.lines
  σ := s.σP Rc
  S := S
  Sd := sD
  sv := sv s
  h0 := h0 s
  len0 := len0 s
  B0 := bytesRead s (h0 s).ptr (200 * len0 s)
  base := base s
  L := L s
  ln := fun j ↦ (ln s j).1
  nl := fun j ↦ wordVal s (out s j + 576#64) 8
  rows := rows s
  A := asrcOf s
  fx := fun k ↦ (segOf s k).fx.toList
  tot := tot s
  seg := seg s
  P := P s
  Sr := sLib
  Sm := sLib
  Sa := sLib
  Sap := sAp
  Sw := sLib

theorem finOf_d [Kraken.Labels] (Rc : Rec) (s : Stop) : (finOf Rc s).d = s.data.dmem := rfl

theorem finOf_R [Kraken.Labels] (Rc : Rec) (s : Stop) : (finOf Rc s).R = R s := rfl

theorem rspOf_m0Of (s : Stop) : rspOf (m0Of s) = R s + 2440#64 := by
  simp only [m0Of, rspOf, R]
  exact NativeRustcX64.Sym.get64_set64_self _ _ _

theorem wordBV {s : Stop} (hf : fits s.dataRegions = true) {a : BitVec 64} (hm : Mapped s.data.dmem a 8) :
    WordAt s.data.dmem a 8 (wb s a).toNat := by
  have h1 := wordAt_val hf hm
  have h2 := wordVal_lt hf a
  have e : (wb s a).toNat = wordVal s a 8 := by
    simp only [wb, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h2
  rw [e]
  exact h1

/-- **`stackParts` gives `FinStack`** of `finOf Rc s`. -/
theorem stack_of [Kraken.Labels] {Rc : Rec} {s : Stop} (h : ∀ p ∈ stackParts s, p.2 () = true) :
    (finOf Rc s).FinStack := by
  have g : ∀ p ∈ stackParts s, p.2 () = true := h
  have hf : fits s.dataRegions = true := g ("fits: the data regions do not overlap", fun _ ↦ fits s.dataRegions) (by simp [stackParts])
  have hsr : sLib ≤ S := of_decide_eq_true (g ("sr, sm, sa: Sr = Sm = Sa = libStackW2 ≤ S", fun _ ↦ decide (sLib ≤ S)) (by simp [stackParts, boundParts]))
  have hsap : sAp + 232 ≤ S := of_decide_eq_true (g ("sap: Sap + 232 ≤ S, Sap = S - 232", fun _ ↦ decide (sAp + 232 ≤ S)) (by simp [stackParts, boundParts]))
  have hsw : sLib ≤ sAp := of_decide_eq_true (g ("sw: Sw = libStackW2 ≤ Sap", fun _ ↦ decide (sLib ≤ sAp)) (by simp [stackParts, boundParts]))
  have hsd : sD + drainFrame ≤ sAp := of_decide_eq_true (g ("sd: Sd + drainFrame ≤ Sap, Sd = Sap - drainFrame", fun _ ↦ decide (sD + drainFrame ≤ sAp)) (by simp [stackParts, boundParts]))
  have hlow : stkR s = s0R s := of_decide_eq_true (g ("low", fun _ ↦ decide (stkR s = s0R s)) (by simp [stackParts, lowPart]))
  have hframe : S + 8 ≤ (R s).toNat ∧ (R s).toNat + 2448 ≤ 2 ^ 64 := of_decide_eq_true (g ("frame", fun _ ↦ decide (S + 8 ≤ (R s).toNat ∧ (R s).toNat + 2448 ≤ 2 ^ 64)) (by simp [stackParts]))
  have halign : (R s).toNat % 16 = 0 := of_decide_eq_true (g ("align", fun _ ↦ decide ((R s).toNat % 16 = 0)) (by simp [stackParts]))
  have hL55 : L s < 2 ^ 55 := of_decide_eq_true (g ("L55", fun _ ↦ decide (L s < 2 ^ 55)) (by simp [stackParts]))
  have hnl : sepB [stkR s] (liveL s) = true := g ("noLive", fun _ ↦ sepB [stkR s] (liveL s)) (by simp [stackParts])
  have hwords : [16, 24, 272, 992].all (fun o ↦ mappedAtB s (fw s o) 8) = true :=
    g ("wL, wBase, wSv, wRows", fun _ ↦ [16, 24, 272, 992].all fun o ↦ mappedAtB s (fw s o) 8) (by simp [stackParts])
  have hwend : wordAtB s (fw s 104) 8 (out s (L s)).toNat = true := g ("wEnd", fun _ ↦ wordAtB s (fw s 104) 8 (out s (L s)).toNat) (by simp [stackParts])
  have hwmask : wordAtB s (fw s 984) 8 (2 ^ 55 - 2) = true := g ("wMask", fun _ ↦ wordAtB s (fw s 984) 8 (2 ^ 55 - 2)) (by simp [stackParts])
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwords
  obtain ⟨m16, m24, m272, m992⟩ := hwords
  refine ⟨⟨hframe.1, hframe.2⟩, halign, hsr, hsr, hsr, hsap, hsw, hsd, hL55, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hp := Prod.mk.inj hlow
    unfold stk at hq
    unfold scratchRet
    show InRange (rspOf (m0Of s) - BitVec.ofNat 64 S0) (S0 + 8) q
    rw [rspOf_m0Of, ← hp.1, ← hp.2]
    exact hq
  · intro q hq ⟨b, hb, hin⟩
    exact sepB_of hnl (q := q) ⟨stkR s, List.mem_singleton_self _, hq⟩ ⟨b, hb, hin⟩
  · rw [finOf_d, finOf_R]; exact wordAt_val hf (mappedAt_of m16)
  · rw [finOf_d, finOf_R]; exact wordBV hf (mappedAt_of m24)
  · rw [finOf_d, finOf_R]; exact wordAt_of hwend
  · rw [finOf_d, finOf_R]; exact wordBV hf (mappedAt_of m272)
  · rw [finOf_d, finOf_R]; exact wordAt_of hwmask
  · rw [finOf_d, finOf_R]; exact wordBV hf (mappedAt_of m992)

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

