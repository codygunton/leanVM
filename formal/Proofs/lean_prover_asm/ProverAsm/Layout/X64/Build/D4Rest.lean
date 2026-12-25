module

public import ProverAsm.Layout.X64.Build.D4Seg
public import ProverAsm.Layout.X64.Build.Seg
public import ProverAsm.Layout.X64.Build.D4Big

/-!
# D4's segment in `Rest`'s shape

`d4_segF`: D4's step from `c5` to `c6` (`SegF`, the outer memory S4's) at the runtime `RunD` with the blocks given
back (`tkB a`), the large path through lane B's kit (`d4Big_of`) from the kit's facts at the dispatch's head
(`D4Head`, a hypothesis).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {M : Model4}

/-- **`RunD`'s live blocks are apart** from the runtime's memory and from each other. -/
theorem runD_liveApart {tk : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (hr : RunD rt σs T pool wp cell sc m0 tk σ d) : LiveApart σ d.dmem := by
  obtain ⟨⟨lines, hD⟩, -⟩ := hr
  exact hD.1.2.1

/-- **D4's segment** (`c5` to `c6`) at the runtime `RunD` with the blocks given back, `Link4`'s model buffers, the
large path through the kit from `D4Head` at the dispatch's head. -/
theorem d4_segF [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a)
      (RunD rt σs T pool wp cell sc m0 (tkB a)))
    (hL : Link4 a M)
    (hhead : ∀ g st, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cH4
      (PH4 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M a) g st →
      D4Head k S σs T pool wp sc tb a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M st) :
    SegF k S σs T pool wp sc tb a m0 c5
      (fun g d => PF2 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M 6 g d ∧ X4D a M g d ∧
        TabKeep m0 d ∧ Win5 a M g) c6 (P6 (RunD rt σs T pool wp cell sc m0 (tkB a)) σs T sc pool wp k tb m0 M a) :=
  fun _ _ hA => d4_seg hp h hS8 hRO runD_liveApart hL (d4Big_of hp hhead) hA

end

end

end ProverAsm.Layout.X64.Build
