module

public import ProverAsm.Bus.X64.Balance.Decompose.Nib
public import ProverAsm.Contract.Commit.MleEvalPar

/-!
# `mle_eval_par`'s call in `prove_balance`: what `BalancePre` gives and what it does not

`cJc_walk`'s `hmle` (`KJobsLoop.lean`) is to come from `MleEvalParSpec`, so the call's state needs
`MleEvalParPre`. Split by origin:

- **From `BalancePre` at the entry** (proved here, no new premise): the tables `oodTables` hold their bytes
  (`tablesAt_ood`: each is among `balanceRodata`'s, `eqRodata` and `oneLabel`), their regions are among
  `balanceRodata`'s (`oodRegions_sub`), and the vtables `mleEvalVtables ++ fillEqVtables` hold their slots
  (`vtables_ood`).
- **`MleParEnv`**, the facts of `MleEvalParPre` that `BalancePre` does not state and `PSideG` does not carry: the
  `tls_index` of `IN_TASK` mapped with its offset word `0`, `IN_TASK` clear, `WORKER_ID`'s `tls_index`, and the
  regions' clauses (`RodataSafe`, `RegionsRo`, `ScratchPre`, `PanicFree`, `SharedApart`, the scratches off the
  stack) over the arguments, `IN_TASK`'s byte, the `tls_index`es, the tables and the vtables.
  `mleEvalParPre_of_env` assembles `MleEvalParPre` from the call's head facts and a `MleParEnv`.

**Open**: `MleParEnv` is an invariant of the call state. Its producer (the entry: the image's TLS and dispatch
setup, not `BalancePre`) and its carry through the sides loop (`PSideG`) are not proved here.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Statement.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `oneLabel`'s table is `F192::ONE`'s 24 bytes. -/
theorem one_bytes : LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0 = wordsLE [1, 0, 0] := by decide +kernel

/-- **Each of `mle_eval_par`'s tables is one of `prove_balance`'s.** -/
theorem oodTables_mem {t : Label × List UInt8} (ht : t ∈ oodTables) : t ∈ balanceRodata := by
  simp only [oodTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [balanceRodata, reduceShuffleBytes, reduceNibbles]
  · simp [balanceRodata, reduceShuffleBytes, reduceNibbles]
  · simp [balanceRodata, productsRodata, eqRodata, layersShuffleBytes, reduceShuffleBytes, reduceNibbles]
  · simp [balanceRodata, productsRodata, eqRodata, reduceShuffleBytes, reduceNibbles]
  · simp [balanceRodata, productsRodata, eqRodata, layersShuffleBytes, reduceShuffleBytes, reduceNibbles]
  · simp [balanceRodata, reduceShuffleBytes, reduceNibbles]
  · have h : (oneLabel, wordsLE [1, 0, 0]) ∈ productsRodata :=
      List.mem_append_left _ (List.mem_append_left _ (by simp [oneLabel]))
    rw [one_bytes]
    exact List.mem_append_right _ h

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **`mle_eval_par`'s tables hold their bytes** where `prove_balance`'s do. -/
theorem tablesAt_ood {m : MachineData} {n : Nat} (h : TablesAt m n balanceRodata) : TablesAt m n oodTables :=
  fun t ht => h t (oodTables_mem ht)

/-- **`mle_eval_par`'s table regions are among `prove_balance`'s.** -/
theorem oodRegions_sub {r : BitVec 64 × Nat} (hr : r ∈ tableRegions oodTables) : r ∈ tableRegions balanceRodata := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact List.mem_map.mpr ⟨t, oodTables_mem ht, rfl⟩

/-- **`mle_eval_par`'s and `fill_eq_table`'s vtables hold their slots** where `prove_balance`'s do. -/
theorem vtables_ood {d : DataMem}
    (h : VtablesAt d (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)) :
    VtablesAt d (mleEvalVtables ++ fillEqVtables) := fun v hv =>
  h v (by
    rcases List.mem_append.mp hv with h1 | h1
    · exact List.mem_append_left _ (List.mem_append_right _ h1)
    · exact List.mem_append_right _ h1)

/-- **What `MleEvalParPre` asks beyond `BalancePre`'s facts**, with the call's arguments' regions `ar`
(`mleRegions`, `IN_TASK`'s byte, the `tls_index`es): the `tls_index`es and `IN_TASK`, and the clauses over the
regions, the tables and the vtables. OPEN: its producer and its carry (see the module's header). -/
structure MleParEnv (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (ar : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  safe : RodataSafe σ pool wp T m.dmem
    (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
      [(TranscriptTier.panicCountAddr, 8)])
  regionsRo : RegionsRo σ m S (ar ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)))
    (tableRegions oodTables)
  scratchPre : ScratchPre T sc (ar ++ (tableRegions oodTables ++
    vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))))
  panicFree : PanicFree S (ar ++ (tableRegions oodTables ++
    vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables))) ++ sc.regions T) m
  sharedApart : SharedApart σ S pool wp T cell sc (ar ++ (tableRegions oodTables ++
    vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)))) m
  scratchOff : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p
  tlsMapped : Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16
  tlsOffset : WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  inTaskClear : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  workerTls : TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)

/-- **`MleEvalParPre`, from the call's head facts and a `MleParEnv`.** -/
theorem mleEvalParPre_of_env {table : List K} {point : List E} {m : MachineData}
    (hdf : m.df = false) (hrsp : (rspOf m).toNat % 16 = 8) (hrt : RtPre rt S σ0 m)
    (hpool : PoolReady σ0 T pool wp cell sc m.dmem) (hks : KsAt m.dmem (reg m .rsi) table)
    (hlen : (reg m .rdx).toNat = table.length) (hpt : BytesAt m.dmem (reg m .rcx) (point.flatMap E.toBytes))
    (hn : (reg m .r8).toNat = point.length) (h63 : point.length ≤ 63) (hres : Mapped m.dmem (reg m .rdi) 24)
    (htab : TablesAt m S balanceRodata)
    (hvt : VtablesAt m.dmem (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables))
    (henv : MleParEnv S σ0 T pool wp cell sc
      (mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) m) :
    MleEvalParPre rt S σ0 T pool wp cell sc table point m :=
  ⟨hdf, hrsp, hrt, hpool, hks, hlen, hpt, hn, h63, hres, tablesAt_ood htab, vtables_ood hvt, henv.safe,
    henv.regionsRo, henv.scratchPre, henv.panicFree, henv.sharedApart, henv.scratchOff, henv.tlsMapped,
    henv.tlsOffset, henv.inTaskClear, henv.workerTls⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
