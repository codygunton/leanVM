module

public import ProverX64V3Clmul.Shim.DecodeOp.Main
public import ProverX64V3Clmul.Shim.DecodeOp.Kept.Keccak
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public meta import ProverX64V3Clmul.Shim.DecodeOp.Main
import all ProverX64V3Clmul.Shim.DecodeOp.Main

/-!
# `decode_op`'s contract, with no new data memory

`decode_op_contract`: `decode_op` maps no new data memory and keeps the direction flag (`WalkKept`). `decode_op_spec` of `Shim/DecodeOp/Main.lean` leaves both open.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp.Kept

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput)

set_option Elab.async false

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- **The dispatch** to the tag's arm. -/
theorem disp_final (hp : Placed code k) (h : Pre k m0) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k m0 frameSize NoOut NoH disp (DispP m0) g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨h20, hlt⟩ := hA.p
  refine At2.walk hp hA wDisp ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hnn1 : WalkKept m0 s1.data := hnn.of_match hA.wf rfl rfl hm
  have hpc' : s1.pc = Host.addrOf (k + armAt[w m0 0]) := hpc.trans (jump_target h hA hlt h20)
  have edge : ∀ i, s1.pc = Host.addrOf (k + (arm i).i) →
      edgeOk2 [] disp (arm i) 4 _ [] = true →
      (disp.dirty ++ []).all (covered [] [] disp (arm i)) = true →
      At2 k m0 frameSize NoOut NoH (arm i) (fun _ _ ↦ True) (gOf [] (disp.envAt k g s.data)) s1 :=
    fun i hpc hok hcv ↦ At2.next hA hm hpc hok (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) trivial
  generalize hj : w m0 0 = j at hlt hpc'
  match j, hlt, hpc' with
  | 0, _, hpc' => exact xor_final hp h hj (edge 14 hpc' (by heavy_decide) (by heavy_decide)) hnn1
  | 1, _, hpc' => exact mul_final hp h hj (edge 78 hpc' (by heavy_decide) (by heavy_decide)) hnn1
  | 2, _, hpc' => exact set_final hp h hj (edge 44 hpc' (by heavy_decide) (by heavy_decide)) hnn1
  | 3, _, hpc' => exact deref_final hp h hj (edge 59 hpc' (by heavy_decide) (by heavy_decide)) hnn1
  | 4, _, hpc' => exact jump_final hp h hj (edge 30 hpc' (by heavy_decide) (by heavy_decide)) hnn1
  | 5, _, hpc' => exact keccak_all hp h hj (edge 102 hpc' (by heavy_decide) (by heavy_decide)) hnn1

/-- **`decode_op(out, rec)`**: from the entry, the return with `decodeOp` of the record's words at
`out` (`StatusOpAt`), memory changed only there and in the frame. -/
theorem decode_op_spec (hp : Placed code k) (h : Pre k m0) :
    Eventually (step1 Host.exe) (Final m0) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at h
  have hnn : WalkKept m0 m0 := WalkKept.refl m0
  have hc0 : ∀ {b : Bool}, (SBool.and (.not (.cmp .ult .W64 (.load 2 0 8) (.lit 5)))
      (.not (.cmp .eq .W64 (.load 2 0 8) (.lit 5)))).eval (entry.envAt k (gE m0) m0) = b →
      (b = true ↔ 5 < w m0 0) := fun {b} hb ↦ by
    rw [← hb, eval_and, eval_not, eval_not, eval_ult _ _ (by decide), eval_eqn _ _ (by decide), toNat_rec h rfl rfl hA
      (o := 0) (by decide) (by decide)]
    simp only [Nat.reduceDiv, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- A tag past `5`.
    have h5 := (hc0 hc.1).mp rfl
    exact .done _ (exit_final h rfl rfl hA hnn hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_bad _ h5)))
  · -- The dispatch.
    have h5 : ¬ 5 < w m0 0 := fun h' ↦ by simpa using (hc0 hc.1).mpr h'
    have h20 : (Sym.load 2 0 8).eval (entry.envAt k (gE m0) m0) = BitVec.ofNat 64 (w m0 0) :=
      rec_load' h rfl rfl hA (o := 0) (by decide) (by decide)
    have hbd : ∀ q ∈ disp.bounds, (q.1.eval (disp.envAt k
        (gOf [(20, .load 2 0 8)] (entry.envAt k (gE m0) m0)) s1.data)).toNat < q.2 := by
      intro q hq
      simp only [disp, mk, List.mem_singleton] at hq
      subst hq
      show ((Sym.load 2 0 8).eval (entry.envAt k (gE m0) m0)).toNat < 6
      rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w_lt _ _)]
      omega
    have hB : At2 k m0 frameSize NoOut NoH disp (DispP m0)
        (gOf [(20, .load 2 0 8)] (entry.envAt k (gE m0) m0)) s1 := by
      have hpc' : s1.pc = Host.addrOf (k + disp.i) := hpc
      have hcv : (entry.dirty ++ [(0, 0, frameSize)]).all
          (covered [(20, .load 2 0 8)] [] entry disp) = true := by heavy_decide
      exact At2.next (B := disp) hA hm hpc' (σ := [(20, .load 2 0 8)]) (p := 4) (lim := [(0, 0, frameSize)])
        (by heavy_decide) (fresh2_none (Nat.le_refl _)) (fun _ hq ↦ (List.not_mem_nil hq).elim) hbd
        (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨h20, by omega⟩
    exact disp_final hp h hB (hnn.of_match hA.wf rfl rfl hm)

end

end ProverX64V3Clmul.Shim.DecodeOp.Kept

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp)

public section

variable [Host] {k : Nat}

/-- **`decode_op(out, rec)`'s postcondition**: the callee-saved registers and data memory kept,
memory changed only in the result and the frame, no new data memory and the direction flag kept
(`WalkKept`), the result `decodeOp`'s on the record's words. -/
@[expose] def Post (m m' : MachineData) : Prop :=
  Saved m m' ∧ SameOutside m.dmem m'.dmem (fun a ↦ InRange (out m) 48 a ∨
      InRange (fbase m) frameSize a) ∧ WalkKept m m' ∧
    StatusOpAt m'.dmem (out m) (decodeOp ((List.range 12).map (w m)))

/-- **`decode_op`'s contract** at its code's address `k`. -/
theorem decode_op_contract (hp : Placed code k) : Spec (Host.addrOf k) (Pre k) Post :=
  fun _ hm ↦ Kept.decode_op_spec hp hm

end

#guard_axioms decode_op_contract

end ProverX64V3Clmul.Shim.DecodeOp
