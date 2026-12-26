module

public import ProverAsm.Runtime.X64.Worker.LoopWait
public import ProverAsm.Runtime.X64.Worker.Meets

/-!
# From the start to the wait loop

At its first wait a worker is at the first cut of its loop (`first_body`), with the registers and the frame that the
loop keeps. Whose bytes are whose from then on is for the pool's contracts to say: the start's hand ends here.
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le

public section

/-- **The loop's first cut**, from the end of the start: `hsys` and `herr` say what the image's loader put into the two
GOT slots. -/
theorem first_body [Host] {k nT : Nat} {m0 : MachineData} {tb pool t num arr : BitVec 64} {d1 : DataMem}
    {st : MachineState} (h : Main.AtLoop k m0 tb pool num d1 st)
    (hcur : WordAt st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat)
    (hsys : WordAt d1 (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat)
    (herr : WordAt d1 (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat) :
    st.pc = Host.addrOf (k + 51) ∧ Body m0 tb pool t num arr nT 51 st.data := by
  have z : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ BitVec.add_zero x
  refine ⟨h.pc, h.rsp, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [kept, cutRegs, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine h.r14.trans ?_
      show pool = pool + 576#64 + BitVec.ofInt 64 (-576)
      rw [BitVec.add_assoc]
      exact (BitVec.add_zero _).symm
    · exact h.rbx _ hsys
    · exact h.rbp _ herr
    · exact h.r15
  · simp only [cutWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | hw
    · exact h.w16
    · have := h.w24
      rwa [← z (tb + addrOf currentDtpoffLabel)] at this
    · exact h.w64
    · show WordAt st.data.dmem (tb + addrOf currentDtpoffLabel + BitVec.ofNat 64 0) 8
        (t + 16#64 + BitVec.ofInt 64 0).toNat
      rw [z]
      exact at0 hcur
    · rw [ite_eq_right (by decide)] at hw
      exact absurd hw List.not_mem_nil

end

end ProverAsm.Runtime.Worker.Loop
