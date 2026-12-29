import ProverX64V3Clmul.Shim.Wave0.Runtime
import ProverX64V3Clmul.Shim.Contracts
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute
import ProverAsm.Heavy

/-!
# Both shims call `start` with RSP 8 modulo 16

`leanvm_prover_prove` takes 912 bytes of stack down to `start`'s return address, `leanvm_prover_execute` 976, both
multiples of 16. So the ABI's alignment at the C entry (`ShimCall`) is `start`'s at its entry.
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime Wave0.Runtime
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)

/-- The C entry's code. -/
def shimCode : Entry → List Directive
  | .prove => ProverX64V3Clmul.Prove.LeanvmProverProve.code
  | .execute => ProverX64V3Clmul.Prove.LeanvmProverExecute.code

/-- The stack from the C entry's RSP down to `start`'s return address. -/
def shimDown : Entry → Nat
  | .prove => 912
  | .execute => 976

/-- The directives of the C entry up to and with the call of `start`. -/
def shimLen : Entry → Nat
  | .prove => 13
  | .execute => 12

theorem shim_run (e : Entry) : Runs (sl (shimCode e) 0 (shimLen e)) (init [shimDown e] [(.rsp, .ptr 0 (shimDown e))])
    (fun S' x => x = .call startLabel ∧ S'.reg .rsp = some (.ptr 0 0)) ∧ shimLen e ≤ (shimCode e).length := by
  cases e <;> decide +kernel

/-- **`start` is entered with RSP 8 modulo 16**, from either C entry's own instructions. -/
theorem start_aligned [Host] {e : Entry} {k : Nat} {st : MachineState} (hp : NativeRustcX64.Placed (shimCode e) k)
    (hpc : st.pc = Host.addrOf k) (hs : StackOk st.data (shimDown e)) (h16 : (rspOf st.data).toNat % 16 = 8) :
    Eventually (step1 Host.exe) (fun c => c.pc = Kraken.label! startLabel ∧
      retOf c.data = Host.addrOf (k + shimLen e) ∧ rspOf c.data = rspOf st.data - BitVec.ofNat 64 (shimDown e) ∧
      (rspOf c.data).toNat % 16 = 8 ∧ c.data.df = st.data.df) st := by
  obtain ⟨⟨S', x, hx, rfl, hr⟩, hl⟩ := shim_run e
  have h1 := hs.1
  have h2 := hs.2.1
  have hd : shimDown e < 2 ^ 64 ∧ shimDown e % 16 = 0 := by cases e <;> decide
  have hn : 0 < shimLen e := by cases e <;> decide
  have hb : (rspOf st.data - BitVec.ofNat 64 (shimDown e)).toNat = (rspOf st.data).toNat - shimDown e := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine exec_at (env := Env.ofMachine st.data [(rspOf st.data - BitVec.ofNat 64 (shimDown e), shimDown e)]
      (fun _ => 0) (Host.addrOf (k + shimLen e)).toBitVec) (k := k) (by simpa using sl_in (a := 0) hp (by omega) hn) hx
    (ProverX64V3Clmul.Shim.Drop.wf_of_list (fun y hy => ?_) (List.pairwise_singleton _ _))
    (fun _ _ => by rw [sl_len (by omega)]; rfl) hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial) fun c hm hpc' => ?_
  · rw [List.mem_singleton] at hy
    subst hy
    refine ⟨fun i hi => hs.2.2 i (by omega), ?_⟩
    unfold NoWrap
    rw [hb]
    omega
  · show rspOf st.data = rspOf st.data - BitVec.ofNat 64 (shimDown e) + BitVec.ofInt 64 (shimDown e : Int)
    rw [BitVec.ofInt_natCast, BitVec.sub_add_cancel]
  · have hrsp : rspOf c.data = rspOf st.data - BitVec.ofNat 64 (shimDown e) :=
      (hm.regs _ _ hr).trans (BitVec.add_zero _)
    rw [sl_len (by omega)] at hpc'
    exact .done _ ⟨hpc'.1, hpc'.2, hrsp, by rw [hrsp, hb]; omega, hm.df⟩

/-- The same from the C caller's side of the call (`ShimCall`). -/
theorem start_aligned_of_shimCall [Host] {e : Entry} {k n cap : Nat} {x : ProverAsm.Statement.Input}
    {R : BitVec 64 → Prop} {buf : BitVec 64} {ret : Int64} {st : MachineState}
    (h : ShimCall e n x R buf cap ret st) (hp : NativeRustcX64.Placed (shimCode e) k)
    (hl : Kraken.label! e.label = Host.addrOf k) (hn : shimDown e ≤ n) :
    Eventually (step1 Host.exe) (fun c => c.pc = Kraken.label! startLabel ∧
      retOf c.data = Host.addrOf (k + shimLen e) ∧ rspOf c.data = rspOf st.data - BitVec.ofNat 64 (shimDown e) ∧
      (rspOf c.data).toNat % 16 = 8 ∧ c.data.df = false) st :=
  (start_aligned hp (h.1.trans hl) (StackOk.mono h.2.2.2.1 hn) h.2.2.2.2.1).mono fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h3, h4, h5.trans h.2.2.2.2.2.1⟩

#guard_axioms start_aligned
#guard_axioms start_aligned_of_shimCall

end ProverX64V3Clmul.Shim.P04
