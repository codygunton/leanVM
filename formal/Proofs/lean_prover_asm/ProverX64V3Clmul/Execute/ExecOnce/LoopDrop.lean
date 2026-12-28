module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNext
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the parts' drop (893 to 931)

The iterator over the parts drops what it has left, then its buffer. The code reaches 893 from the loop only on `None`,
which no part is, and before the loop with no part (`PNone`): nothing is left, so the loop over the parts left (910 to
922) is dead. The last part goes to 925 straight (`c849_step`).

- `c893_step`: no part, to 925;
- `c925_step`: the parts' buffer (ghost 48) freed if there is a part (`T ≠ 0`), to 931.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- The parts' buffer: `T` slots of 56 bytes, no block for none. -/
def slotsBlk (T : Nat) (p : BitVec 64) : List Region := if T = 0 then [] else [(p, 56 * T)]

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop} {T : Nat}
  {g0 g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

/-- **893's step** with no part: to 925. -/
theorem c893_step (hp : Placed code k) (he : Entry c) (h49 : g 49 = BitVec.ofNat 64 0) (h80 : g 80 = g 48)
    (hM : HeldM c bl M) (hA : AtD k c D c893 P g st) (hP : PAft c g0 bl M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c925 (PAft c g0 bl M) g' st') st := by
  have hrs : c893.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨hk0, -⟩ := ok_c893
  have hcnd : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 49) (.lit 56))) (.var 80)).eval
      (c893.envAt k g st.data) = true := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq]
    rw [show (c893.envAt k g st.data).vars 49 = _ from h49, show (c893.envAt k g st.data).vars 80 = _ from h80,
      ← BitVec.ofNat_mul, Nat.zero_mul]
    exact BitVec.add_zero _
  refine At2.walk hp hA wk893 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ absurd (hcnd.symm.trans hc.1) (by decide), trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + c925.i) := hpc
  exact .done _ ⟨_, fun _ ↦ rfl, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (frameAl_carry (A := c893) (B := c925) (g := g) (d := st.data)
      (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
      fun q hq ↦ hA.m.bounds q.1 q.2 hq)
    (frame_covD (A := c893) (B := c925) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
      rfl rfl rfl rfl (by rfl))
    (hP.leaf he hrs hA hM hm (edgeOk2_within hk0) fun _ _ ↦ rfl)⟩

/-- **925's step**: the parts' buffer freed if there is one, to 931. -/
theorem c925_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S)
    (h49 : g 49 = BitVec.ofNat 64 T) (hT : T < 2 ^ 64) (hnd : ∀ b ∈ slotsBlk T (g 48), b ∉ bl)
    (hM : HeldM c (slotsBlk T (g 48) ++ bl) M) (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d)
    (hA : AtD k c D c925 P g st) (hP : PAft c g0 (slotsBlk T (g 48) ++ bl) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c931 (PAft c g0 bl M') g' st') st := by
  have hrs : c925.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨hk0, hk1⟩ := ok_c925
  have hz : g 49 = 0 ↔ T = 0 := by
    rw [h49, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT]
    rfl
  refine At2.walk hp hA wk925 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no part
    have h0 : T = 0 := hz.mp (of_decide_eq_true (cmp0E.symm.trans hc.1))
    have hpc' : st'.pc = Host.addrOf (k + c931.i) := hpc
    subst h0
    have hL : PAft c g0 bl M (gOf [] (c925.envAt k g st.data)) st'.data :=
      hP.leaf he hrs hA hM hm (edgeOk2_within hk0) fun _ _ ↦ rfl
    exact .done _ ⟨_, fun _ ↦ rfl, At2.next hA hm hpc' hk0 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := c925) (B := c931) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c925) (B := c931) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      { hL with mem := hMM _ hL.mem }⟩
  · -- `free`
    have h0 : T ≠ 0 := fun h ↦ of_decide_eq_false (cmp0E.symm.trans hc.1) (hz.mpr h)
    have hbk : slotsBlk T (g 48) = [(g 48, 56 * T)] := ite_eq_right h0
    rw [hbk] at hP hM hnd
    exact free_ret he hl hfree (A := c925) (B := c931) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) rfl hk1 (callOk2_within hk1) (fun _ h ↦ h) call_c925_1
      (X := (g 48, 56 * T)) rfl (hnd _ (List.mem_singleton_self _)) hM hM' hMM hA hP hm hpc

#guard_axioms c893_step
#guard_axioms c925_step

end

end ProverX64V3Clmul.Execute.ExecOnce
