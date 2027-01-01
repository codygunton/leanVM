import ProverX64V3Clmul.Runtime.ZeroedSiteEntry
import ProverX64V3Clmul.Runtime.ZeroedSiteWitness
import ProverX64V3Clmul.Runtime.ZeroedSiteWhir
import ProverAsm.Heavy

/-!
# C12.04: the requests of the prover's calls of `__rust_alloc_zeroed`

`zeroedWrapperRequestAt` is the corrected text, for all seven ways into the three calls. The site lemmas of `Runtime/ZeroedSite*.lean` prove it.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Runtime.ZeroedSite

/-- The first entry of the wrapper that `st` reaches asks for RDI bytes at the alignment `a`, with a layout's bounds, and `st` is that entry, called from `m` to return to directive `i`. -/
abbrev RequestAt [Host] (k i a : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ZeroedCall k i m st ∧ zeroedWrapperRequestFirstAt st (reg st.data .rdi).toNat a

/-- **No example of a run of the WHIR function from its entry to directive `4636` (`WhirRun`), the seventh way, is shown.** `Runtime.Witness.C12.zeroedWrapperRequestAt_outer` shows the premises of the other six ways together, with `standard`'s contract.

**C12.04: at each call of `__rust_alloc_zeroed` in the pinned prover the request is that of a valid layout.** The size is positive and a multiple of the alignment, the alignment is a power of two, their sum is at most `2 ^ 63`, and an alignment of at most the
size is at most `16`. There are three calls and seven ways to them; each clause walks the pinned code from a directive before the call.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text asks the same of every later entry of the wrapper that the machine reaches, also of a later call with another request. So it can not be proved of a real run; `zeroedWrapperRequestAt_of_first` has the premise that it needs.

**Weaker**: only the first entry is spoken of. The clause for directive `4636` starts at the entry of the WHIR function, in a given execution, and takes that the function's own steps write none of the runtime's memory and that its calls return by their contracts
(`WhirRun`), that R10 is at least 2 at `4636`, and `standard`'s contract. The proof of the WHIR function has to give these. This clause has as one end a stop inside `standard`. `q` is any condition:
if `standard` stops under `q` only at a failed allocation, so does this run (`AllocStopIf`). C4.01 proves that premise for `q = True`, and for `q = False` it is `StandardSpec`.

**Stronger**: the sites, their code and their sizes are named. The first text left the site, the size and the alignment to the reader. -/
def zeroedWrapperRequestAt : Prop :=
  ∀ [Host] {k : Nat},
    -- `Witness::prove`: the pads
    (NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k → ∀ st : MachineState, Frame st.data 0 →
      (st.pc = Host.addrOf (k + 1945) →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1953) ∨ RequestAt k 1965 8 st.data st') st) ∧
      (st.pc = Host.addrOf (k + 1954) → Eventually (step1 Host.exe) (RequestAt k 1965 8 st.data) st)) ∧
    (NativeRustcX64.Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k →
      -- the WHIR prover: `vec![0; 1 << n]`, from the three places that set R13
      (∀ st : MachineState, Frame st.data 1920 →
        (st.pc = Host.addrOf (k + 4863) → Eventually (step1 Host.exe) (fun st' ↦
          st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1150" ∨ st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
            RequestAt k 4888 1 st.data st') st) ∧
        (st.pc = Host.addrOf (k + 7035) → Eventually (step1 Host.exe) (fun st' ↦
          st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨ RequestAt k 4888 1 st.data st' ∨ st'.pc = Host.addrOf (k + 7037)) st) ∧
        (st.pc = Host.addrOf (k + 7525) → Eventually (step1 Host.exe) (fun st' ↦
          st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨ RequestAt k 4888 1 st.data st') st)) ∧
      -- the same call, by the fourth way, from the function's entry
      (∀ {rt : Runtime} {S : Nat} {σ₀ : RtState} {q : Prop},
        (∀ σ dim, SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)) → ∀ {t : Nat → MachineState}, Trace t → ∀ {i : Nat},
        (t i).pc = Kraken.label! ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.entryLabel → WhirEntry rt S σ₀ (t i).data →
        ∃ p, i ≤ p ∧ (t p).pc = Host.addrOf (k + 10) ∧ ∀ {n : Nat} {σ : RtState}, WhirRun rt S k (t i).data t p σ₀ n σ → (t n).pc = Host.addrOf (k + 4636) →
          2 ≤ (reg (t n).data .r10).toNat →
          Eventually (step1 Host.exe) (fun st' ↦
            st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1521" ∨ st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_741" ∨ AllocStopIf q st' ∨
            st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1312" ∨ st'.pc = Kraken.label! rustAllocLabel ∨
            st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨ ∃ m' : MachineData, RequestAt k 4888 1 m' st') (t n)) ∧
      -- the WHIR prover: `vec![0; len]`
      (∀ st : MachineState, Frame st.data 464 → st.pc = Host.addrOf (k + 5111) → Eventually (step1 Host.exe) (fun st' ↦
          st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1429" ∨ st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_874" ∨
            RequestAt k 5120 1 st.data st') st))

theorem zeroedWrapperRequestAt_holds : Deployment.C12.Target.zeroedWrapperRequestAt := fun {_ _} ↦
  ⟨fun hp _ hf ↦ ⟨witness_site_head hp hf, witness_site_div hp hf⟩, fun hp ↦
    ⟨fun _ hf ↦ ⟨whir_site_shift_fall hp hf, whir_site_shift_loop hp hf, whir_site_shift_sort hp hf⟩,
      fun hs _ ht _ hpc he ↦ whir_site_shift_from_entry hs hp ht hpc he, fun _ hf ↦ whir_site_len hp hf⟩⟩

end

#guard_axioms zeroedWrapperRequestAt_holds

end Deployment.C12.Target
