import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Layout.X64.Build.Nested2
import ProverAsm.Layout.X64.Build.S3.Fail
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverAsm.Heavy

/-!
# C7.04: `Blocks::place`, 1552 to 2009

`StatePrefixReturn`: from D2's end at 1552, S3 (`S3.s3_run_kp`: the committed stack `q` is kept) and D3's site (`site_2009`) to S4's start, or a failed allocation; and then the `KECCAK` input column's window of `q` holds the states'
words (`keccakInputsOf`) and the rest of the placement's extent is as at 1552.
-/

namespace Deployment.C7.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Layout.X64.Build.Back
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.Witness.Columns
local notation "code" => ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- C7.04, `keccak::Blocks::place`, from D2's end at 1552 to S4's start at 2009: S3 (its padding call at 1828) and D3's placed writer. From `BuildPre` at 118 and the state that D2 leaves at
`c1552` (`AtT … c1552 (PSk …)`: `splitStack`'s buffers and windows, `q`'s buffer at ghost 95), the run reaches S4's start with D3's site done (`JoinedAt`), or a failed `Vec` allocation (`FailStop`: with `StopFacts`,
which refutes S3's panics, the one stop). Then the window of `q`'s `KECCAK` column, at `q`'s address at 1552 and the placement's index, holds the states' words (`keccakInputsOf`: `50` slots of `steps`), and the rest of the
placement's extent (its `2 ^ variableCount` words, past the column) is as at 1552: no write into the spare slots. The host places `Blocks::place`'s code, its jobs and `block_lanes_into`, under the runtime's contracts
(`BuildCalls`). The caller supplies the lanes' block (`LanesHeld`), the thread's place (`sc.tbs 0 = tb`) and the pool's (`PoolPlaced`, `PoolPlaces`). C7.03 owns the carve, C9 the writer's implementation. -/
def StatePrefixReturn [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ k, Placed code k → ∀ σ T sc a m₀,
    BuildCalls rt Sw tb cell sc.off → BuildStack rt S → StopFacts a → a.LanesHeld → sc.tbs 0 = tb →
    PoolPlaced σ T pool wp cell sc m₀.dmem → (2 ≤ T → PoolPlaces σ T pool wp cell sc m₀.dmem) →
    BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀ →
    ∀ g st, ProverAsm.Layout.X64.Build.T.AtT k m₀ D2.c1552 (PSk none rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m₀) g st →
      Eventually (step1 Host.exe) (fun st' =>
        FailStop st' ∨ (∃ g' s, JoinedAt none rt S σ T pool wp cell sc a k tb m₀ g' s st') ∧
          ∃ p, a.layout.placements.getD LeanVM.Protocol.Verifier.qkeccak none = some p ∧
            KsAt st'.data.dmem (off (g 95) (8 * p.index)) (keccakInputsOf a.blocks (stepsOf a)).toList ∧
            ∀ q, InRange (off (off (g 95) (8 * p.index)) (8 * (keccakInputsOf a.blocks (stepsOf a)).size))
                (8 * (2 ^ p.variableCount - (keccakInputsOf a.blocks (stepsOf a)).size)) q →
              st'.data.dmem.get? q = st.data.dmem.get? q) st

theorem StatePrefixReturn_holds [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) :
    StatePrefixReturn rt S Sw pool wp cell tb := by
  intro k hp σ T sc a m₀ B BS hf hL htb hP hpl h g st hA
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hc⟩ :=
    (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).build
  obtain ⟨_, _, _, _, hms, _, hmal, hcal, hre, hpos, hfree, _, htls, hplt, -⟩ := B.contracts.1
  have hw := B.worker
  have hs := BS.drain
  have hl := BS.lanes
  have hsite := BS.site
  have e2 : drainFrame = 128 := rfl
  have e3 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have := StopOk.failStop hf
  obtain ⟨Sl, hSl⟩ : ∃ Sl, Sl = max rt.budget (max 744 ProverAsm.Statement.Keccak.linearStack) := ⟨_, rfl⟩
  have h1 : rt.budget ≤ Sl := by omega
  have hbl : BlockLanesS FailStop rt (Sl + 1400) :=
    .of_placed hc.blockLanes hc.lanes hc.linear (hmal.up h1) (hcal.up h1) (hfree.up h1) (Nat.le_refl _) (by omega) (by omega)
  refine (S3.s3_run_kp (Stp := FailStop) hp.but (BuildPre.held h).1 (by omega) hbl hA).bind fun s1 hx ↦ ?_
  rcases hx with ⟨g1, hA1, hK⟩ | hx
  swap
  · exact .done _ (.inl hx)
  obtain ⟨S2, hS2⟩ : ∃ S2, S2 = max rt.budget (ProverAsm.Statement.Keccak.linearStack - 1328) := ⟨_, rfl⟩
  refine (site_2009 (Stp := FailStop) (S2 := S2) hp.but hcb.run hcb.lanes hcb.linear (BuildPre.held h).1 hL
    (B.drain (S2 + 2728) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (htb ▸ B.lone) hA1).mono fun st' hy ↦ ?_
  rcases hy with hy | hJ
  · exact .inl hy
  obtain ⟨σw, W⟩ := state_window (BuildPre.held h).1 hL (by omega) hP hpl hA1
  have h9 : At2009 none FailStop (stackQ s1.data) rt S σ T pool wp cell sc a k tb m₀ st' := .inr ⟨g1, s1, cut_stack hA1, hJ⟩
  have hmem : 0 < a.mem.len := by
    obtain ⟨κ, hκ⟩ := hf.memLen
    rw [hκ]
    exact Nat.two_pow_pos κ
  rcases lanes_2009 (BuildPre.held h).1 hL (by omega) hmem W h9 with hy | ⟨-, hks⟩
  · exact .inl hy
  refine .inr ⟨⟨g1, s1, hJ⟩, ?_⟩
  obtain ⟨Q, hQ, hbase, hWQ, hQle, hApart, -⟩ := W.column
  obtain ⟨L, hL1, hsame⟩ := joined_same (BuildPre.held h).1 (by omega) hmem hJ
  have hq := cut_stack hA1
  have hb204 := cut_base hA1
  obtain ⟨k94, k95, kmem⟩ := hK
  have e95 : stackBuf s1.data = g 95 := by
    rw [← k95]
    exact (Prod.mk.inj hq).2.symm
  have ebase : windowBase s1.data = off (g 95) (8 * Q.index) := by rw [hbase, e95]
  have hst : stepsOf a = 2 ^ rowsLog a := (cut_window hA1).1
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [← ebase, hst]
    exact hks
  · intro q hq'
    have hsz : (keccakInputsOf a.blocks (stepsOf a)).size = windowWords a := by
      simp only [keccakInputsOf, Array.size_ofFn, windowWords, qkeccakSlots_eq, hst]
    rw [hsz, ← ebase] at hq'
    have hLrow : L = rowsLog a := Nat.pow_right_injective (Nat.le_refl 2) (hL1.symm.trans hst)
    have hww : 50 * 2 ^ L = windowWords a := by
      unfold windowWords
      rw [hLrow]
    have hfw : (g 94).toNat = frameWord s1.data 904 := by
      have h1 := (Prod.mk.inj hq).1
      have h2 := W.stackLe
      rw [← k94, h1]
      show (BitVec.ofNat 64 (frameWord s1.data 904)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      omega
    have hfb : 8 * frameWord s1.data 904 ≤ 2 ^ 63 := by
      have := W.stackLe
      omega
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
    have hq_eq : off (windowBase s1.data) (8 * windowWords a) + BitVec.ofNat 64 j =
        g 95 + BitVec.ofNat 64 (8 * Q.index + (8 * windowWords a + j)) := by
      rw [ebase]
      unfold off
      rw [add_ofNat_add, add_ofNat_add]
    have hlt : 8 * Q.index + (8 * windowWords a + j) < 8 * frameWord s1.data 904 := by omega
    have hin : InRange (g 95) (8 * (g 94).toNat) (g 95 + BitVec.ofNat 64 (8 * Q.index + (8 * windowWords a + j))) := by
      rw [hfw]
      exact inR _ hlt
    have hcol : ¬ InRange (g1 204) (8 * (50 * 2 ^ L)) (g 95 + BitVec.ofNat 64 (8 * Q.index + (8 * windowWords a + j))) := by
      intro hc
      rw [← hb204, ebase, hww] at hc
      obtain ⟨j', hj', hq2⟩ := inRange_eq hc
      unfold off at hq2
      rw [add_ofNat_add] at hq2
      have h3 := congrArg BitVec.toNat (add_left_cancel hq2)
      simp only [BitVec.toNat_ofNat] at h3
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
    have hin' : InRange (g1 95) (8 * (g1 94).toNat) (g1 95 + BitVec.ofNat 64 (8 * Q.index + (8 * windowWords a + j))) := by
      rw [k95, k94]; exact hin
    rw [hq_eq, ← k95]
    rw [← k95] at hcol
    refine (hsame _ hin' hcol).trans (kmem _ ?_)
    rw [← k95, ← k94]; exact hin'

#guard_axioms StatePrefixReturn_holds

end Deployment.C7.Target
