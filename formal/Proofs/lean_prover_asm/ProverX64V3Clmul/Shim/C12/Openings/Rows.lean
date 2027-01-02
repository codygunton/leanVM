import ProverAsm.Commit.X64.Rows.RbEnd
import ProverX64V3Clmul.Ntt.RowsDisp.Open
import ProverAsm.Heavy

/-!
# C12.11, clause 1: the opening of a dispatch of `rows` is reached from its entry

`to_rebuild`: from the entry of `rows` (`RowsPre`, `RowsMore`) of a codeword that keeps nothing (tag 2), with two threads or more and
two batches or more, the run is at the store that opens the dispatch of `Rebuild::run` with all premises of `Opened.drainEntry`
(`AtRowsOpened`), or at a refused allocation.
-/

namespace Deployment.C12.Openings

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.RowsDisp ProverAsm.Commit.X64.Rows
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFor)
open ProverAsm.Commit.X64.RebuildNext (NextSpec)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

/-- **All premises of `RowsDisp.Opened.drainEntry` on the states**: the site's first directive `m1`, the opening `o`. -/
def AtRowsOpened [Host] (X : PubSite) (c : Call) (k S : Nat) (o : MachineState) : Prop :=
  ∃ ls σ m1, Opened X c m1 o.data ∧ X.Ok ∧ Pre X c ∧ S + drainFrame + 608 ≤ c.S ∧ c.rt.budget ≤ S ∧ PoolSite X c ls σ m1 ∧
    o.pc = Host.addrOf (k + X.opens)

/-- **The opening of `Rebuild::run`'s dispatch is reached** from the entry of `rows`; `c` is the site's base, with the call's stack,
its threads and its RSP. -/
theorem to_rebuild [Host] {k : Nat} {rt : Runtime} {S Sr Sn N start n : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
    {ka kf kr kb kl N0 Sd Sc : Nat} (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code k) (hmal : MallocSpec rt Sr)
    (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S) (hnext : NextSpec rt Sn)
    (hSn : Sn + 608 ≤ S) (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb) (hkl : Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0))
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (h2 : UsizeAt m0.dmem (reg m0 .rdx) 2)
    (hok : ∀ deep maxG nl, Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0 →
      RebuildOk N start deep maxG nl n msg.length ∧ 2 ≤ 2 ^ (N - deep) / 8) (hT : 2 ≤ T) :
    Eventually (step1 Host.exe) (fun o ↦ AllocAbort o ∨ ∃ c : Call, c.S = S ∧ c.T = T ∧ 2 ≤ c.n ∧ rspOf c.m0 = rspOf m0 ∧
      AtRowsOpened runSite c k Sd o) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨deep, maxG, nl, hW⟩ := Rebuilt.of_pre hpre hmore h2
  obtain ⟨ev, tb, hN⟩ : ∃ ev tb, NttAt m0.dmem (reg m0 .rsi) ev tb N := by
    obtain ⟨-, -, -, -, ev, tb, hN, -⟩ := hpre
    exact ⟨ev, tb, hN⟩
  refine (rebuild_site hp hmal hres hSr hnext hSn hpre hmore hW (hok _ _ _ hW).1).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨L, cap, cs, g, σ, h1⟩
  · exact .done _ (.inl h1)
  refine (h1.opened hp hN hE hkb hkl hent hT (hok _ _ _ hW).2).mono fun o ⟨σ', m1, hS, hpc, hO⟩ ↦ .inr ?_
  refine ⟨_, rfl, rfl, (hok _ _ _ hW).2, rfl, _, σ', m1, hO, runSite_ok, h1.site.site h1.batches (by decide), ?_, ?_, hS, hpc⟩
  · have := hE.claimStack
    show Sd + drainFrame + 608 ≤ S
    unfold drainFrame
    omega
  · have := hE.budget
    show rt.budget ≤ Sd
    omega

#guard_axioms to_rebuild

end Deployment.C12.Openings
