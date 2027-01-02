module

public import ProverAsm.Bus.X64.Balance.Share.MleCall
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A committed column at `ζ`: the call of `mle_eval_par` in `decompose_prove` (directive 5273)

- `InputsRo`: the inputs are off what `mle_eval_par` and the pool's threads only read. The premise that the call's clauses on a column ask, as `BalanceCall.bytecodeRo` does for the bytecode.
- `AtEntry.com_in`, `AtEntry.comRo`: a committed column is an input, only read.
- `Body.mleJob`: the call, from the callee's entry to its return, or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The inputs are in none of the constants, vtables and `tls_index`es that `mle_eval_par` and the pool's threads read.** The caller gives it: the inputs lie in its live blocks and in its own frame. -/
def InputsRo [Kraken.Labels] (c : Call) : Prop := ∀ q, c.a.inputs q →
  ¬ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions balanceRodata ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) q ∧ ¬ ThreadRo q

end

public section

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

/-- **A committed column is an input.** -/
theorem AtEntry.com_in (hE : AtEntry c) {j : Nat} (hj : j < c.a.cols.length) : KsAt c.m0.dmem (c.a.colBufs.getD j 0) c.a.cols[j] ∧ ∀ q, InRange (c.a.colBufs.getD j 0) (8 * c.a.cols[j].length) q → c.a.inputs q := by
  have h := hE.call.inputs
  refine ⟨(h.inputsAt.2.2.2.2.2.2.1.2.2 j hj).2.2.2.2, fun q hq ↦ Classical.byContradiction fun hn ↦ ?_⟩
  have hagree : ∀ p, c.a.inputs p → (c.m0.dmem.erase q).get? p = c.m0.dmem.get? p := fun p hp ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show c.a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  obtain ⟨-, hb⟩ := ((h.stable _ hagree).2.2.2.2.2.2.1.2.2 j hj).2.2.2.2
  obtain ⟨i, hi, e⟩ := exists_off hq
  have := hb i (by rw [length_flatMap K_length]; exact hi)
  rw [← e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at this
  cases this

/-- **A committed column** that is not empty is only read, and off the other data that `mle_eval_par` reads. -/
theorem AtEntry.comRo (hE : AtEntry c) (hI : InputsRo c) {j : Nat} (hj : j < c.a.cols.length) (hn : 0 < c.a.cols[j].length) :
    RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 [(c.a.colBufs.getD j 0, 8 * c.a.cols[j].length)] ∧
      ∀ q, InRange (c.a.colBufs.getD j 0) (8 * c.a.cols[j].length) q → ¬ InRegions CutState.mleRo q ∧ ¬ ThreadRo q := by
  obtain ⟨hk, hin⟩ := hE.com_in hj
  exact ⟨(hE.inputRo (by omega) hk.1 hin).1, fun q hq ↦ ⟨off_mleRo (hI q (hin q hq)).1, (hI q (hin q hq)).2⟩⟩

/-- A committed column's words at a cut. -/
theorem Body.com (hE : AtEntry c) (h : Body c σ' lines own δ m) {j : Nat} (hj : j < c.a.cols.length) : KsAt m.dmem (c.a.colBufs.getD j 0) c.a.cols[j] := by
  obtain ⟨hk, hin⟩ := hE.com_in hj
  exact ⟨hk.1, fun t ht ↦ (h.inputs hE (hin _ (inRange_lt' (by rw [length_flatMap K_length] at ht; exact ht)))).trans (hk.2 t ht)⟩

end

section
variable [Host] {k S0 Sw i j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st1 : MachineState} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {R : List (BitVec 64 × Nat)}

/-- **The call of `mle_eval_par` for a job**: the committed column `j`, whole at `κ` coordinates, at the first `κ` coordinates of the held point `zeta`, the value to the frame's `1248`. -/
theorem Body.mleJob (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hI : InputsRo c) (h1 : Body c σ' lines (psBlocks c pv ++ R) 8 st1.data)
    (h2 : Sent c pv sp bytes σ' st1.data) {z : BitVec 64} {zn κ : Nat} (hz : (z, zn) ∈ psBlocks c pv ++ R) {zeta : List E} (hzn : 24 * zeta.length ≤ zn) (hpt : EsAt st1.data.dmem z zeta) (hκ : κ ≤ zeta.length) (hκ63 : κ ≤ 63)
    (hj : j < c.a.cols.length) (hlen : c.a.cols[j].length = 2 ^ κ) (hpc : st1.pc = Kraken.label! mleEvalParLabel) (hret : retOf st1.data = Host.addrOf (k + i))
    (hdi : reg st1.data .rdi = bf c.m0 1248) (hsi : reg st1.data .rsi = c.a.colBufs.getD j 0) (hdx : (reg st1.data .rdx).toNat = 2 ^ κ) (hcx : reg st1.data .rcx = z) (h8 : (reg st1.data .r8).toNat = κ) (hr : Reaches s0 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + i) ∧ ∃ σ'' lines'', Body c σ'' lines'' (psBlocks c pv ++ R) 0 st'.data ∧ Sent c pv sp bytes σ'' st'.data ∧ Stay c [(1248, 1272)] (psBlocks c pv ++ R) st1.data st'.data ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) ∧ BytesAt st'.data.dmem (bf c.m0 1248) (mleK (c.a.colsA.getD j #[]) (zeta.take κ)).toBytes) ∨ BalanceRefused k s0 st') st1 := by
  obtain ⟨C, hC⟩ := hE.comRo hI hj (by rw [hlen]; exact Nat.two_pow_pos _)
  have hpl : (zeta.take κ).length = κ := by rw [List.length_take]; omega
  have hcol : c.a.cols[j].toArray = c.a.colsA.getD j #[] := by
    simp [BalanceArgs.colsA, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hj]
  rw [← hcol]
  exact h1.mle hB hS hbud ho hE h2 hz (by rw [hpl]; omega) (bytes_take hpt.2 _) (by rw [hpl]; exact hκ63) (by decide) (by rw [hpl]; exact hlen) C hC hpc hret hdi hsi (by rw [hlen]; exact hdx) hcx (by rw [hpl]; exact h8) (h1.com hE hj) hr

end

#guard_axioms AtEntry.comRo
#guard_axioms Body.mleJob

end

end ProverAsm.Bus.X64.Balance.CutState
