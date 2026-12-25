module

public import ProverAsm.Layout.X64.Build.Early
public import ProverAsm.Layout.X64.Build.S2Step
public import ProverAsm.Layout.X64.Build.S2Chain
public import ProverAsm.Layout.X64.Build.S2BScanRun
public import ProverAsm.Layout.X64.Build.S2BWalks
public import ProverAsm.Layout.X64.Build.S2BWalksA
public import ProverAsm.Layout.X64.Build.S2BWalksB
public import ProverAsm.Layout.X64.Build.S2BWalksBR
public import ProverAsm.Layout.X64.Build.S2BWalksM1
public import ProverAsm.Layout.X64.Build.S2BWalksM1b
public import ProverAsm.Layout.X64.Build.S2BWalksP
public import ProverAsm.Layout.X64.Build.S2BWalksRv
public import ProverAsm.Layout.X64.Build.D2Run
public import ProverAsm.Layout.X64.Build.Spec
public import ProverAsm.Layout.X64.Build.S3Keep

/-!
# The segments before S4 (`Early`), from the segments not yet proved

`early_of`: `Early` (from the fragment's start to S4's start `c4`, or a stop) from

- **S1 and D1** (`early_c339`, proved);
- **S2's allocations** (`toC829`, proved): `q` (`c339_step`, `c534_step`), the output and input words' buffers
  (`c574_run`), to `c829`;
- **the placements' scan** (`scan_run` with its walk checks `scanWalks`, proved): from `c829P` (`c829` with ghost 41
  `210`, `start_g41`) to the sort or the join;
- the scan's end to S2's end `c1038` (`SegS2b`) and D2 (`SegD2`): hypotheses; the hand-off from D2 to S3 is
  `c1552_c3` (proved, in `toC4`);
- S3 (`s3_runW`, proved, with `block_lanes_into`'s contract at `Sb`) and D3 (`SegD3`, a hypothesis):
  `segS3D3_of`.

The runtime along S2 to D3 is the one D1's dispatch leaves (`RunD` with no block given back, `runD_ok`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **The scan's walk checks** hold: each family's module's. -/
theorem scanWalks : ScanWalks where
  w829 := w829P_ok
  wA n hn := wA_ok ⟨n, by omega⟩
  wM1 n hn := wM1_ok ⟨n, hn⟩
  wM1b n hn := wM1b_ok ⟨n, hn⟩
  wB n h1 h2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact wB_ok ⟨m, by omega⟩
  wBR n h1 h2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact wBR_ok ⟨m, by omega⟩
  wRv n h1 h2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact wRv_ok ⟨m, by omega⟩
  wP n h1 h2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact wP_ok ⟨m, by omega⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sw Sj : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- `QAt` (`c534_step`'s and `c339_step`'s facts at `c574`) gives `c574`'s (`X574`). -/
theorem PA.x574 {it : BitVec 64} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PA R (QAt σs T sc m0) σs T pool wp k tb it m0 g d) : PA R (X574 σs T sc m0) σs T pool wp k tb it m0 g d := by
  obtain ⟨⟨⟨hB, σ, ⟨hr, hx⟩, hb⟩, h23⟩, hrest⟩ := hP
  exact ⟨⟨⟨hB, σ, ⟨hr, X574.of_qAt hx⟩, hb⟩, h23⟩, hrest⟩

/-- **S2's allocations**: from `split_stack`'s start (`c339`) to the allocations' end (`c829`), or a stop. -/
theorem toC829 (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
      (PR R σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtS (k := k) S σs T pool wp tb sc m0 R c829 (X829 σs T sc m0 a) g st2) ∨ AtStop st2) st := by
  have run574 : ∀ s, (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ _ => False) c574 (PA R (QAt σs T sc m0) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g s) →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtS (k := k) S σs T pool wp tb sc m0 R c829 (X829 σs T sc m0 a) g st2) ∨ AtStop st2) s :=
    fun s ⟨_, hA⟩ => c574_run hp h hS8 hSr hmal hRO { hA with p := PA.x574 hA.p }
  refine (c339_step hp h hS8 hSr hmal hRO hA).bind fun s1 h1 => ?_
  rcases h1 with ⟨_, hA1⟩ | hA1 | hs
  · exact (c534_step hp h hS8 hRO hA1).bind fun s2 h2 => h2.elim (run574 s2) fun hs => .done _ (.inr hs)
  · exact run574 s1 hA1
  · exact .done _ (.inr hs)

/-- **S2 up to the scan's end**: the allocations (`toC829`), then the placements' scan from `c829P`, to the sort or
the join, or a stop. -/
theorem toScanEnd (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c339
      (PR R σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (ScanEnd (k := k) S σs T pool wp tb sc m0 R a) st :=
  (toC829 hp h hS8 hSr hmal hRO hA).bind fun _ hs => hs.elim
    (fun ⟨_, hA1⟩ => scan_run hp h hS8 hSr hmal hres hRO scanWalks
      (at2_c829P hA1 (start_g41 h hA1.p.1.1.1)))
    fun hs => .done _ (.inr (.inr hs))

/-- **S2 past the scan** (`SegS2b`): from the sort or the join to S2's end (`c1038`) with `X1038`, or a stop. -/
def SegS2b (k S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (R : RtState → MachineData → Prop) : Prop :=
  ∀ st, ScanEnd (k := k) S σs T pool wp tb sc m0 R a st →
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c1038
        (PA R (X1038 σs T sc m0 a) σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ AtStop st2) st

/-- **The segments before S4** (`Early`), from S2 past the scan (`SegS2b`), D2 (`SegD2`) and D3 (`SegD3`), at the
runtime D1's dispatch leaves; the runtime's contracts at `Sj` (`malloc`, `__tls_get_addr`, the futex wake, `drain`),
`g_powers`' trampoline's (`GPowersJobSpec`), `do_reserve_and_handle`'s for the placements' pairs and
`block_lanes_into`'s with `Sb + 8 ≤ S` bytes of stack. -/
theorem early_of (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    {off : Nat} (hoff : sc.off = off) (hC : Contracts rt Sj tb cell off) (hSj : Sj + drainFrame + 8 ≤ S)
    (hgj : GPowersJobSpec rt Sj off cell) (hres : ReserveSpecFor coreReserveSym 24 8 true rt Sj)
    (hS2b : SegS2b k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    (hD2 : SegD2 k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    (hD3 : SegD3 k S σs T pool wp tb sc a m0 (RunD rt σs T pool wp cell sc m0 []))
    {Sb : Nat} (hSb : Sb + 8 ≤ S) (hbl : BlockLanesIntoSpec rt Sb) :
    Early k rt S σs T pool wp cell tb sc a m0 := by
  subst hoff
  obtain ⟨-, -, -, -, hmal, -, -, -, -, hwake, htls, hplt, -, -, -, -, hdr, -⟩ := hC
  have hS8 : 8 ≤ S := by unfold drainFrame at hSj; omega
  have hSr : Sj + 8 ≤ S := by unfold drainFrame at hSj; omega
  have hcg : ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes :=
    fun i hi l hl j hj hin =>
      ProverAsm.Runtime.TlsScratch.gotApart h.2.2.2.2.1.2.2.2.1 hi hin l hl j hj (by simp [InRange])
  have hRO := runD_ok h hS8 (fun _ h => absurd h List.not_mem_nil) hcg
  refine (early_c339 hp h hSr hmal htls hplt hSr hwake hSj hdr.1 hgj).bind fun s1 h1 => ?_
  rcases h1 with ⟨_, hA1⟩ | hs
  · refine (toScanEnd hp h hS8 hSr hmal hres hRO hA1).bind fun s2 h2 => (hS2b s2 h2).bind fun s3 h3 => ?_
    rcases h3 with ⟨_, hA3⟩ | hs
    · refine (toC4 h hD2 (segS3D3_of hp h hS8 hSb hbl hRO (fun _ _ hr => hr.1.elim fun _ hd => hd.1.2.1) hD3) hA3).mono fun _ h4 => ?_
      rcases h4 with ⟨g, M, hL, hA4⟩ | hs
      · exact .inl ⟨g, M, hL, hA4⟩
      · exact .inr hs
    · exact .done _ (.inr hs)
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.scanWalks
#guard_axioms ProverAsm.Layout.X64.Build.early_of
