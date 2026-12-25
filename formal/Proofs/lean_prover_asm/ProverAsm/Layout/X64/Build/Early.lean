module

public import ProverAsm.Layout.X64.Build.D1End
public import ProverAsm.Layout.X64.Build.D1InlineRun
public import ProverAsm.Layout.X64.Build.Start

/-!
# The build fragment's first segments: S1 and `g_powers`' dispatch (D1)

From the fragment's start (directive 118, `BuildPre`) to `split_stack`'s start (`c339`) with the facts S2 starts
from (`PR` with the runtime a dispatch leaves, `RunD` with no block given back), or a stop:

- `toCT`: S1, the start at `c0` (`start_at`), `malloc`'s call (`c0_step`, `cM_step`) and `__tls_get_addr`'s
  (`cZ_step`), to `cT`;
- `wake_run`: the wake loop from worker `t + 1`'s head with the bound `n ≤ t` (`PWn`) to `drain`'s call, by
  `T - n`;
- `toC339`: D1, `IN_TASK` set (`cT_step`), the publication (`cD_step`), then the inline path (`inline_run`) or the
  wake loop, `drain` (`cS_step`) and the join (`cJ_step`), to `c339` (`c339_runD`);
- `early_c339`: both, from the start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sw Sj : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **S1**: from the fragment's start, `malloc` and `__tls_get_addr` (with `Sr + 8 ≤ S` bytes of stack) to `cT`,
or a stop. -/
theorem toCT (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cT
        (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) ∨ AtStop st)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hA0 := start_at (k := k) h (by omega)
    (Out := OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (H := fun _ _ => False) (P := P0 m0)
    (fun _ hq => hq.2) rfl
  refine (c0_step hp h hSr hmal hA0).bind fun st1 h1 => ?_
  rcases h1 with ⟨g, hA⟩ | ⟨g, hA⟩ | hs
  · refine (cM_step hp h (by omega) hA).bind fun st2 h2 => ?_
    rcases h2 with ⟨g, hA⟩ | hs
    · exact (cZ_step hp h hSr htls hplt hA).mono fun _ h => .inl h
    · exact .done _ (.inr hs)
  · exact (cZ_step hp h hSr htls hplt hA).mono fun _ h => .inl h
  · exact .done _ (.inr hs)

/-- **The wake loop** from worker `t + 1`'s head, `n ≤ t`, to `drain`'s call: each turn raises the bound, which
stays below `T - 1`, so the loop ends within `T - n` turns. -/
theorem wake_run [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSw : Sw + 8 ≤ S) (hwake : FutexWakeSpec Sw) :
    ∀ N n st, T - n < N →
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cWH
        (PWn rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0 n) g st) →
      Eventually (step1 Host.exe) (fun st2 =>
        ∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cS
          (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  intro N
  induction N with
  | zero => intro n st hn; omega
  | succ N ih =>
    intro n st hn ⟨g, hA⟩
    have hnT : n + 1 < T := by
      obtain ⟨t, ht, hP⟩ := hA.p
      have := hP.2.1
      omega
    refine (cWH_step hp h hS8 hA).bind fun st1 h1 => ?_
    rcases h1 with hA1 | ⟨g1, hA1⟩ | hs
    · exact ih (n + 1) st1 (by omega) hA1
    · refine (cWP_step hp h hS8 hSw hwake hA1).bind fun st2 h2 => ?_
      rcases h2 with hA2 | ⟨g2, hA2⟩ | hs
      · exact ih (n + 1) st2 (by omega) hA2
      · refine (cWF_step hp h hS8 hA2).bind fun st3 h3 => ?_
        rcases h3 with hA3 | hs
        · exact ih (n + 1) st3 (by omega) hA3
        · exact .done _ hs
      · exact .done _ hs
    · exact .done _ hs

/-- **D1**: from `cT` to `split_stack`'s start (`c339`) with `PR` at the runtime a dispatch leaves (`RunD`, no
block given back), or a stop; the futex wake with `Sw + 8 ≤ S` bytes of stack, `drain` and `g_powers`'
trampoline with `Sj` below `drain`'s frame. -/
theorem toC339 [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSw : Sw + 8 ≤ S) (hwake : FutexWakeSpec Sw) (hSj : Sj + drainFrame + 8 ≤ S)
    (hd : DrainSpecRaceFree rt Sj cell sc.off) (hgj : GPowersJobSpec rt Sj sc.off cell)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) cT
      (PT rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
        (fun g d => PR (fun σ d' => RunD rt σs T pool wp cell sc m0 [] σ d' ∧ GBuf g d') σs T pool wp k tb
          (tb + addrOf inTaskDtpoffLabel) m0 g d) g st2) ∨
      AtStop st2) st := by
  have fin : ∀ s, (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False)
      c339 (PJ rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g s) →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
          (fun g d => PR (fun σ d' => RunD rt σs T pool wp cell sc m0 [] σ d' ∧ GBuf g d') σs T pool wp k tb
          (tb + addrOf inTaskDtpoffLabel) m0 g d) g st2) ∨
        AtStop st2) s :=
    fun s ⟨g, hA⟩ => .done _ (.inl ⟨g, c339_runD h hA⟩)
  have drain : ∀ s, (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) cS (PW rt σs T pool wp cell sc k tb (tb + addrOf inTaskDtpoffLabel) m0) g s) →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
          (fun g d => PR (fun σ d' => RunD rt σs T pool wp cell sc m0 [] σ d' ∧ GBuf g d') σs T pool wp k tb
          (tb + addrOf inTaskDtpoffLabel) m0 g d) g st2) ∨
        AtStop st2) s := fun s ⟨g, hA⟩ =>
    (cS_step hp h hS8 hSj hd hgj hA).bind fun s1 h1 =>
      h1.elim (fun ⟨_, hA1⟩ => (cJ_step hp h hS8 hA1).bind fin) fun hs => .done _ (.inr hs)
  refine (cT_step hp h hS8 hA).bind fun s1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | hs
  · refine (cD_step hp h hS8 hA1).bind fun s2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | ⟨g2, hA2⟩ | hS
    · exact (inline_run hp h hS8 hA2).bind fin
    · obtain ⟨t, hP⟩ := hA2.p
      exact (wake_run hp h hS8 hSw hwake (T + 1) 0 s2 (by omega)
        ⟨g2, { hA2 with p := ⟨t, Nat.zero_le _, hP⟩ }⟩).bind drain
    · exact drain s2 hS
  · exact .done _ (.inr hs)

/-- **S1 and D1** from the fragment's start to `split_stack`'s start (`c339`), or a stop. -/
theorem early_c339 [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hSw : Sw + 8 ≤ S) (hwake : FutexWakeSpec Sw)
    (hSj : Sj + drainFrame + 8 ≤ S) (hd : DrainSpecRaceFree rt Sj cell sc.off)
    (hgj : GPowersJobSpec rt Sj sc.off cell) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
        (fun g d => PR (fun σ d' => RunD rt σs T pool wp cell sc m0 [] σ d' ∧ GBuf g d') σs T pool wp k tb
          (tb + addrOf inTaskDtpoffLabel) m0 g d) g st2) ∨
      AtStop st2) ⟨m0, Host.addrOf (k + 118)⟩ :=
  (toCT hp h hSr hmal htls hplt).bind fun _ h1 =>
    h1.elim (fun ⟨_, hA⟩ => toC339 hp h (by omega) hSw hwake hSj hd hgj hA) fun hs => .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.early_c339
