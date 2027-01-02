import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Witness.CommitRows

/-!
# C4.04, C4.06 and C4.07 on the joint host

`Deployment.C4.Target.keep_window_premises_two`, `first_data_premises_two` and `deep_premises_two` (`Witness/CommitRows.lean`)
take the host's facts as premises. Here they are instantiated on `hostS` (`Joint/Host.lean`), where all of them hold:

- the placement of the commitment's functions (`commit_placedS`), the runtime's contracts `RuntimeContracts (wrt 64) 64
  (jobStack 64)` (`stand_contracts`), `bcmp`'s (`stand_bcmp`), the room in the heap and `free` (`rooms_host`), the C
  library's `__cxa_thread_atexit_impl` returning (`cContracts`), the thread pointer of the state `mC`, and the library's
  answers (this host's library has no entry);
- the state at the commitment's first call of `transform`: a pool of two threads, the runtime `sT` with its live block
  and the bytes it owns, and the real Merkle sink (`keepSink`).

Each theorem then applies the row's theorem at the state it names.

**The schedule.** The host's `drain` is a stand-in: it runs one claim of all tasks on the caller's thread and the second worker
takes no claim (`Place/Stand.lean`, `prove_stand_transform`). The pinned `drain` needs real threads, which no host of the
witness makes. So no state of these examples has a worker that claims work (C4.07's plan row); that part is open.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64
  ProverAsm.Commit.X64.Keep
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.Stand ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit (ExactPlanAt)
open ProverAsm.Witness.Place.All (cellsAt)
open Deployment.C4.Target

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The call of `transform` at the commitment's first call, with two threads**: all premises of `DeepPremises`, the runtime
`wrt 64` and two threads, and the run from the entry to the state at 842 or a failed allocation
(`deep_premises_two`, whose proof this is, with the call's threads and runtime in the statement). -/
theorem deep_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : ProverAsm.Contract.Commit.Room.Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64)
    (hcr : CxaReturnsSpec (wrt 64) 64) (hb : (mC G C).fsBase = Host.tp)
    (hlive : ∀ s, Host.library.entry s.pc → ∃ t, Host.library.ans s t) :
    ∃ (c : Call) (Ss k Sc St Sg Sr : Nat) (σ0 : RtState) (sc0 : Scratches) (mCommit : MachineData) (msg : List K)
      (b w : Nat) (buf : BitVec 64) (pin : JPins), DeepPremises c Ss k Sc St Sg Sr σ0 sc0 mCommit msg b w buf pin ∧
        c.T = 2 ∧ c.rt = wrt 64 ∧ σ0 = sT ∧
        Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.MemoryAbort st ∨ c.AtM k c.inTask c842 (fun _ => True) st)
          ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨m, _, kt, Sc, St, Sg, Sm, -, htb, H, -, b, w, buf, σ, lines, cx, pin, a, -, -, -, -, -, hsink, hst, hC, hfr,
    hP⟩ := keep_window_premises_two hF hT hP hR hbc hroom hcr hb hlive
  obtain ⟨-, -, -, -, -, hD, -, hI, ⟨Ss', hpre⟩, -, hm⟩ := id hP
  let c : Call := ⟨wrt 64, Host.exe, transformStack 64, Ss', σ, 2, pE, wE, cellW, { scW C with lines := lines },
    keepArgs (mC G C) (zs 1024) b w buf, readJobP cx sT 2 (scW C) 4 (mC G C) (zs 1024) pin a, readJ (mC G C) 4 pin,
    readHeap 4 (mC G C) pin, m⟩
  have H : c.Parts (sinkStack 64) kt Sc St Sg Sm := by
    show WholeParts (wrt 64) _ _ cellW ((scW C).tbs 0) _ kt Sc St Sg Sm
    rw [htb]
    exact H
  have E : c.Entry c.inTask :=
    .of_clauses ⟨hpre, Nat.le_trans (Nat.le_add_left _ _) H.tlsStack, hm.argSource, hm.argResult⟩ hD hI hm
  exact ⟨c, sinkStack 64, kt, Sc, St, Sg, Sm, sT, scW C, mC G C, zs 1024, b, w, buf, pin,
    ⟨rfl, rfl, ⟨cx, a, rfl⟩, rfl, rfl, H, E, hP, hsink, hst, hC, hfr⟩, rfl, rfl, rfl,
    (H.start E rfl).bind fun _ h => H.mid842 (allocStops H.finish) E rfl h⟩

#guard_axioms deep_two


/-- **C4.04 on the joint host**: at the entry of `transform` at the commitment's first call, with a pool of two threads, the
runtime `wrt 64` and the real Merkle sink, all premises of `FirstData` hold, and the run reaches the first gathered pass, the
end of the transpose with the window's first rows, or a failed allocation. -/
theorem c404_joint : ∃ (_ : End) (c : Call) (Ss k Sc St Sg Sr : Nat), c.exe = Host.exe ∧ c.Parts Ss k Sc St Sg Sr ∧
    c.Entry c.inTask ∧ c.T = 2 ∧ c.rt = wrt 64 ∧
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.MemoryAbort st ∨
      (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨
      (¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧
        c.TpEnd k c.inTask st ∧
        ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts,
          BytesAt st.data.dmem (off c.a.w (8 * (r * c.a.numNtts + l)))
            ((c.a.lane l).getD r 0).toBytes)) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨E⟩ := end_exists
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨c, Ss, k, Sc, St, Sg, Sr, σ0, sc0, mc, msg, b, w, buf, pin, ⟨e, -, -, -, -, hp, he, -⟩, hT, hr, -, -⟩ :=
    deep_two factsS threadsS commit_placedS (stand_contracts (B := 64) (S := 64) (Nat.le_refl 64) (jobStack 64))
      (stand_bcmp 64) (rooms_host 64 64 h1 flagsS h3) (cContracts h1 flagsS h2 h3).cxaReturns rfl
      (fun _ h => False.elim h)
  exact ⟨E, c, Ss, k, Sc, St, Sg, Sr, e, hp, he, hT, hr, FirstData_holds c Ss k Sc St Sg Sr e hp he⟩

/-- **C4.06 on the joint host**: from the entry of `transform` at the commitment's first call, the run reaches the state at 842
(`deep_two`), and from there `DeepAndHandOver` gives the return with the exact plan, so the run from the entry ends at the
return of `transform` or in a failed allocation. -/
theorem c406_joint : ∃ (_ : End) (c : Call) (Ss k Sc St Sg Sr : Nat) (σ0 : RtState) (sc0 : Scratches)
    (mCommit : MachineData) (msg : List K) (b w : Nat) (buf : BitVec 64) (pin : JPins),
    DeepPremises c Ss k Sc St Sg Sr σ0 sc0 mCommit msg b w buf pin ∧ c.T = 2 ∧ c.rt = wrt 64 ∧
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.MemoryAbort st ∨
      c.Returned st ∧ ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨E⟩ := end_exists
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨c, Ss, k, Sc, St, Sg, Sr, σ0, sc0, mc, msg, b, w, buf, pin, hD, hT, hr, -, hrun⟩ :=
    deep_two factsS threadsS commit_placedS (stand_contracts (B := 64) (S := 64) (Nat.le_refl 64) (jobStack 64))
      (stand_bcmp 64) (rooms_host 64 64 h1 flagsS h3) (cContracts h1 flagsS h2 h3).cxaReturns rfl
      (fun _ h => False.elim h)
  obtain ⟨e, ha, hj, hJ, hH, hp, he, hpre, hsink, hst, hC, hfr⟩ := hD
  refine ⟨E, c, Ss, k, Sc, St, Sg, Sr, σ0, sc0, mc, msg, b, w, buf, pin,
    ⟨e, ha, hj, hJ, hH, hp, he, hpre, hsink, hst, hC, hfr⟩, hT, hr, ?_⟩
  exact hrun.bind fun mid h => h.elim (fun hm => .done _ (Or.inl hm)) fun hm =>
    (DeepAndHandOver_holds c Ss k Sc St Sg Sr σ0 sc0 mc msg b w buf pin mid e ha hj hJ hH hp he hpre hsink hst hC hfr
      hm).bind fun _ hs => hs.2

/-- **C4.07 on the joint host**: all premises of `KeepWindowReturn` hold at a state of the commitment's first call of
`transform`, with a pool of two threads, the runtime `wrt 64` at `sT` and the real Merkle sink, and from it `transform` returns
at 3568 with the hole left alone, or stops in a failed allocation. -/
theorem c407_joint : ∃ (_ : End) (m0 m : MachineData), KeepWindowPremises (wrt 64) (transformStack 64) (sinkStack 64) 4 sT 2
    pE wE cellW tbP (scW (startOf cellsAt)) (zs 1024) m0 m ∧
    ∃ k : Nat, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.MemoryAbort st ∨
      st.pc = Host.addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧ HoleKept m st.data)
      ⟨m, Kraken.label! transformLabel⟩ := by
  obtain ⟨E⟩ := end_exists
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  have hk := keep_window_premises_two factsS threadsS commit_placedS
    (stand_contracts (B := 64) (S := 64) (Nat.le_refl 64) (jobStack 64)) (stand_bcmp 64)
    (rooms_host 64 64 h1 flagsS h3) (cContracts h1 flagsS h2 h3).cxaReturns rfl (fun _ h => False.elim h)
  obtain ⟨m, k, kt, Sc, St, Sg, Sm, hpl, htb, H, hret, b, w, buf, σ, lines, cx, pin, a, h1', h2', h3', h4', h5', hsink,
    hst, hC, hfr, hP⟩ := hk
  refine ⟨E, _, m, ⟨k, kt, Sc, St, Sg, Sm, hpl, htb, H, hret, b, w, buf, σ, lines, cx, pin, a, h1', h2', h3', h4', h5',
    hsink, hst, hC, hfr, hP⟩, k, hpl, ?_⟩
  exact KeepWindowReturn_holds _ _ _ _ _ _ _ _ _ _ _ _ _ m k kt Sc St Sg Sm hpl htb H hret b w buf σ lines cx pin a h1' h2'
    h3' h4' h5' hP hsink hst hC hfr |>.mono fun _ h => h.imp id fun ⟨x, y, _, z, _⟩ => ⟨x, y, z⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
