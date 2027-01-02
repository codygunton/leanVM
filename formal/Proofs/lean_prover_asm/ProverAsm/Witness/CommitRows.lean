module

public import ProverAsm.Commit.X64.Keep.DeepTarget
public import ProverAsm.Commit.X64.Keep.FirstDataTarget
public import ProverAsm.Commit.X64.Keep.KeepWindowTarget
public import ProverAsm.Witness.CommitHost
import ProverAsm.Commit.X64.Keep.TransformCode
import ProverAsm.Runtime.LibcWitness.SetupRun
import ProverAsm.Heavy

/-!
# States with the premises of the commitment's rows C4.04, C4.06 and C4.07

All three are at the commitment's first call of `transform` (3567), on the run from the example state `mC`
(`Witness/CommitHost.lean`), with two threads and the real Merkle sink.

- `keep_window_premises_two`: the premises of `KeepWindowReturn` (C4.07).
- `first_data_premises_two`: those of `FirstData` (C4.04).
- `deep_premises_two`: those of `DeepAndHandOver` (C4.06) but the one on the state at 842, and the run to a state at 842
  with that premise, or to a stop. Open: no state at 842 is shown in Lean; the recorded runs reach 842.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64 ProverAsm.Commit.X64.Keep
open ProverAsm.Runtime.LibcWitness (wrt wrtR CContracts)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit.Room (Rooms)

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

public section

/-- The runtime's contracts hold those of the C library. -/
theorem libc_of [Host] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off) (hcr : CxaReturnsSpec rt S) :
    CContracts rt S tb := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hcr⟩

/-- **All premises of the row hold together in a state**, with two threads and the real Merkle sink: the state at the
commitment's first call of `transform`, on the run from the example state `mC`. The premises here are the host's: the
pinned code, the contracts of the C library and the runtime, and room in the heap of its `malloc`. -/
theorem keep_window_premises_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64)
    (hcr : CxaReturnsSpec (wrt 64) 64) (hb : (mC G C).fsBase = Host.tp)
    (hlive : ∀ s, Host.library.entry s.pc → ∃ t, Host.library.ans s t) :
    ∃ m, KeepWindowPremises (wrt 64) (transformStack 64) (sinkStack 64) 4 sT 2 pE wE cellW tbP (scW C) (zs 1024)
      (mC G C) m := by
  have hC := CommitCode.of_placed hP
  obtain ⟨kt, hkt⟩ := hC.transform
  obtain ⟨k, hp, hrun⟩ := commit_call_twoTo (fun _ _ _ h =>
    let ⟨h1, hr⟩ := h.alloc Once.boxCalls_exits; h1.elim (fun h => ProverX64V3Clmul.Runtime.AllocAbort.of_alloc h hr) fun h => ProverX64V3Clmul.Runtime.AllocAbort.of_raw h.1 h.2 hr) hF hT hP hR.1.1 (libc_of hR.1 hcr) hroom
  obtain ⟨st, -, hret, hcall, -⟩ := ProverAsm.Runtime.LibcWitness.SetupRun.reached (Q := _) (e := _) (st := _) hb hlive hrun
  exact ⟨st.data, k, kt, _, _, _, _, hp, tb_eq.symm,
    transform_parts hC hkt hR rfl hbc (Nat.le_refl _), hret, hcall⟩

/-- The entry of `transform` at a call of the commitment, as a call of the row. -/
theorem entry_of_window [Host] {rt : Runtime} {Sr Ss lanes : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 m : MachineData}
    (h : KeepWindowPremises rt Sr Ss lanes σ0 T pool wp cell tb sc msg m0 m) :
    ∃ (c : Call) (k Sc St Sg Sm : Nat), c.m0 = m ∧ c.exe = Host.exe ∧ c.Parts Ss k Sc St Sg Sm ∧ c.Entry c.inTask := by
  obtain ⟨_, kt, Sc, St, Sg, Sm, -, rfl, H, -, b, w, buf, σ, lines, cx, pin, a, -, -, -, -, -, -, -, -, -, hP⟩ := h
  obtain ⟨-, -, -, -, -, hD, -, hI, ⟨Ss', hpre⟩, -, hm⟩ := id hP
  let c : Call := ⟨rt, Host.exe, Sr, Ss', σ, T, pool, wp, cell, { sc with lines := lines }, keepArgs m0 msg b w buf,
    readJobP cx σ0 T sc lanes m0 msg pin a, readJ m0 lanes pin, readHeap lanes m0 pin, m⟩
  exact ⟨c, kt, Sc, St, Sg, Sm, rfl, rfl, H,
    .of_clauses ⟨hpre, Nat.le_trans (Nat.le_add_left _ _) H.tlsStack, hm.argSource, hm.argResult⟩ hD hI hm⟩

/-- **All premises of the row hold together in a state**, at the commitment's first call of `transform`. The premises here
are the host's, as in `keep_window_premises_two`. -/
theorem first_data_premises_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64)
    (hcr : CxaReturnsSpec (wrt 64) 64) (hb : (mC G C).fsBase = Host.tp)
    (hlive : ∀ s, Host.library.entry s.pc → ∃ t, Host.library.ans s t) :
    ∃ (c : Call) (k Sc St Sg Sm : Nat), c.exe = Host.exe ∧ c.Parts (sinkStack 64) k Sc St Sg Sm ∧ c.Entry c.inTask := by
  obtain ⟨m, h⟩ := keep_window_premises_two hF hT hP hR hbc hroom hcr hb hlive
  obtain ⟨c, k, Sc, St, Sg, Sm, -, h1, h2, h3⟩ := entry_of_window h
  exact ⟨c, k, Sc, St, Sg, Sm, h1, h2, h3⟩

/-- **A call with all premises of the row but the one at 842, and its run to 842**, or to a stop: the commitment's first
call of `transform`. The premises here are the host's, as in `keep_window_premises_two`. -/
theorem deep_premises_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64)
    (hcr : CxaReturnsSpec (wrt 64) 64) (hb : (mC G C).fsBase = Host.tp)
    (hlive : ∀ s, Host.library.entry s.pc → ∃ t, Host.library.ans s t) :
    ∃ (c : Call) (Ss k Sc St Sg Sr : Nat) (σ0 : RtState) (sc0 : Scratches) (mCommit : MachineData) (msg : List K)
      (b w : Nat) (buf : BitVec 64) (pin : JPins), DeepPremises c Ss k Sc St Sg Sr σ0 sc0 mCommit msg b w buf pin ∧
        Eventually (step1 Host.exe) (fun st => (ProverX64V3Clmul.Runtime.AllocAbort st ∨ LibAbort st) ∨ c.AtM k c.inTask c842 (fun _ => True) st)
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
    ⟨rfl, rfl, ⟨cx, a, rfl⟩, rfl, rfl, H, E, hP, hsink, hst, hC, hfr⟩,
    (H.start E rfl).bind fun _ h => H.mid842 (allocStops H.finish) E rfl h⟩

end

#guard_axioms keep_window_premises_two
#guard_axioms first_data_premises_two
#guard_axioms deep_premises_two

end Deployment.C4.Target
