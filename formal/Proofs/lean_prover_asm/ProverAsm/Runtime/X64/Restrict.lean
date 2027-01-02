module

public import ProverAsm.Runtime.X64.WriteConf
public import ProverX64V3Clmul.Runtime.Ghost.Run
public import ProverX64V3Clmul.Runtime.Ghost.Bound
import ProverAsm.Heavy

/-!
# A segment that reads only its own bytes

A segment proved under `WConf.claim rt Wr`, which bounds its writes alone, on the memory that holds the bytes `Rd` and no other, reads only `Rd`: it runs as a claim's
segment (`RunStepIn … Rd Wr`) on any memory with those bytes (`confine`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustcX64 Kraken.X64

public section

/-- **The bytes `Rd` of a memory**, alone. -/
theorem exists_restrict (Rd : BitVec 64 → Prop) (d : DataMem) :
    ∃ g : DataMem, (∀ q, Rd q → g.get? q = d.get? q) ∧ ∀ q, (g.get? q).isSome → Rd q := by
  classical
  obtain ⟨g, hg⟩ := exists_mem fun q ↦ if Rd q then d.get? q else none
  refine ⟨g, fun q hq ↦ by rw [hg, ite_eq_left hq], fun q hq ↦ ?_⟩
  rw [hg] at hq
  by_contra h
  rw [ite_eq_right h] at hq
  exact absurd hq (by decide)

/-- **A segment that runs on `Rd`'s bytes alone is confined to them.** It ends in `Q` of the memory `g'` that it leaves from `g`; the real memory is `g'` on `Rd`,
changed only on `Wr`, and no byte of it is unmapped. -/
theorem confine [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState} {g : DataMem}
    (hg : ∀ q, Rd q → g.get? q = st.data.dmem.get? q) (hd : ∀ q, (g.get? q).isSome → Rd q)
    (h : Eventually (WConf.claim rt Wr).tr Q ⟨{ st.data with dmem := g }, st.pc⟩) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ ∃ g', Q ⟨{ st'.data with dmem := g' }, st'.pc⟩ ∧
      (∀ q, Rd q → st'.data.dmem.get? q = g'.get? q) ∧ SameOutside st.data.dmem st'.data.dmem Wr ∧ Kept st.data.dmem st'.data.dmem) st :=
  (eventually_pair (Rd₀ := fun _ ↦ True) (Wr₀ := Wr) h st.data.dmem (.init (fun q _ h ↦ hd q h) (fun _ h _ ↦ h) (fun q hq ↦ (hg q hq).symm)
    fun q _ hs ↦ by rw [← hg q (hd q hs)]; exact hs)).monoR fun _ ⟨g', hf, hq⟩ ↦
    ⟨g', hq, hf.rd, fun q hq ↦ (hf.out q hq).2, hf.kept⟩

end

end ProverAsm.Runtime.X64
