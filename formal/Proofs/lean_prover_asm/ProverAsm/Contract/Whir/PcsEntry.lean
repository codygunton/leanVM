module

public import ProverAsm.Contract.Whir.RecEntry
public import ProverAsm.Contract.Whir.PcsOpen

/-!
# The entry of `pcs::open`, with what the opening's jobs read

`PcsEntry` is what a caller of `pcs::open` gives for the run from its entry to the opening's: the precondition `PcsOpenPre`, and `openRo`, the read-only data that `OpenPre` asks of `pcs::open`.
`openNeed` and `pcsNeed` are the stacks of the two functions over that of the recursive prover.

`Witness/PcsOpen.lean` has a state where it holds.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64

/-- **The entry of `pcs::open`**: its precondition, and what the opening's jobs read and no code writes, as `OpenPre` asks it of `pcs::open` (`openRo`). The query counts' array is a region of the opening's
arguments, so it is apart from that data (`counts`). `few`: the proof is short and the threads are few, so no vector that the run grows comes to the size that `capacity_overflow` refuses. `takenIn`: the blocks that the call
takes are listed in `owned`, each once; as the listed blocks are apart, it frees none twice. A caller takes the taken blocks themselves for `owned`. -/
structure PcsEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m : MachineData) : Prop where
  pre : PcsOpenPre rt S σ T pool wp tb cell sc a m
  ro : RegionsRo σ m S (a.regions ++ a.owned ++ [a.oodBlock m.dmem] ++ a.psBufs.blocks) openRo
  counts : ∀ r ∈ openRo, Apart r.1 r.2 a.queryArray.1 a.queryArray.2
  consts : TablesAt m S openJobTables ∧ ∀ j ∈ openJumps, JumpTab m.dmem j.1 j.2.length fun i ↦ j.2.getD i ""
  tls : TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)
  safe : RodataSafe σ pool wp T m.dmem openRo ∧ ScratchPre T sc openRo ∧ ∀ r ∈ sc.regions T, OffStack m S r.1 r.2
  once : ClaimOnceVtableAt m.dmem ∧ OnceErrnoSlot S m
  links : ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked
  few : a.openings.length < 2 ^ 50 ∧ a.proof.length < 2 ^ 60 ∧ FewThreads T
  takenIn : (a.taken m.dmem).Subperm a.owned

/-- The taken blocks are at different addresses. -/
theorem PcsEntry.takenApart [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m : MachineData} (h : PcsEntry rt S σ T pool wp tb cell sc a m) :
    ((a.taken m.dmem).map (·.1)).Nodup := by
  have h1 := ((List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp h.ro.1.2).1).1).2.1)
  obtain ⟨l, hp, hs⟩ := h.takenIn
  have h2 : (a.taken m.dmem).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := (hp.pairwise_iff fun {x y} (hxy : Apart x.1 x.2 y.1 y.2) => Or.symm hxy).mp (h1.sublist hs)
  exact nodup_of_apart h2 fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2

/-- The opening's stack, `S0` for the library: its frame and the return address over the recursive prover's. -/
def openNeed (S0 : Nat) : Nat := openStack (recStack S0)

/-- The stack of `pcs::open`. -/
def pcsNeed (S0 : Nat) : Nat := pcsOpenStack (openNeed S0)

end ProverAsm.Contract.Whir

end
