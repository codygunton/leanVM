module

public import ProverAsm.Layout.X64.Build.D4Fill

/-!
# D4's segment: from D4's start to S5's start

`cL4_loop`: from the loop's head at cell `i`, each round (`cL4_step`, `cC4_step`, `cG4_step`) writes cell `i` and
goes to cell `i + 1`, until S5's start after the last cell; by induction on the cells left. `d4_seg`: D4's start
`c5` to S5's start `c6` (`SegF`), the small fill below a block of cells (`c5_small`, `cP4_step`, the loop), the large
one above it (`D4Big`, a hypothesis).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {R₂ : RtState → MachineData → Prop} {M : Model4}

/-- **`build`'s layout has `N_COLUMNS` placements** (`210`), at least `179`. -/
theorem placements_ge (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    179 ≤ a.stackLayout.placements.length := by
  have e : a.layout.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e210 : ProverAsm.Model.Layout.Verifier.nColumnsRs = 210 := by decide
  show 179 ≤ a.layout.placements.length
  omega

/-- **The small fill's loop** from its head at cell `i`: to S5's start with the memory image. -/
theorem cL4_loop [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hLA : ∀ {σ : RtState} {d : MachineData}, R₂ σ d → LiveApart σ d.dmem) (hL : Link4 a M) :
    ∀ n g st, At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4
      (PL4 R₂ σs T sc pool wp k tb m0 M a) g st → a.mem.len - (g 233).toNat = n →
      Eventually (step1 Host.exe) (Done6 k S σs T pool wp sc tb a m0 R₂ M) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hA hn
    have hi := hA.p.2.1
    refine (cL4_step hp h hS8 hRO hA).bind fun st1 ⟨g1, hA1, e1⟩ => ?_
    refine (cC4_step hp h hS8 hRO hLA hL (placements_ge h) hA1).bind fun st2 ⟨g2, hA2, e2⟩ => ?_
    refine (cG4_step hp h hS8 hRO hLA hA2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3, e3⟩ | hD
    · refine ih (a.mem.len - (g3 233).toNat) (by rw [e3, e2, e1]; omega) g3 st3 hA3 rfl
    · exact .done _ hD

/-- **D4's segment**: from D4's start (`c5`, the buffers after the six tables' fills) to S5's start (`c6`) with the
memory image, below a block of cells by the small fill, above by the memory image's dispatch (`D4Big`). -/
theorem d4_seg [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂)
    (hLA : ∀ {σ : RtState} {d : MachineData}, R₂ σ d → LiveApart σ d.dmem) (hL : Link4 a M)
    (hbig : D4Big k S σs T pool wp sc tb a m0 R₂ M) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) c5 (P5 R₂ σs T sc pool wp k tb m0 M a) g
      st) :
    Eventually (step1 Host.exe) (Done6 k S σs T pool wp sc tb a m0 R₂ M) st := by
  have loop := fun {g} {st} (hA : At2 k m0 8 (Out4 S σs pool wp T sc tb m0 a) (fun _ _ => False) cL4
      (PL4 R₂ σs T sc pool wp k tb m0 M a) g st) => cL4_loop hp h hS8 hRO hLA hL _ g st hA rfl
  refine (c5_small hp h hS8 hRO hbig hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | ⟨g1, hA1⟩ | hD
  · refine (cP4_step hp h hS8 hRO hA1).bind fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | hD
    · exact loop hA2
    · exact .done _ hD
  · exact loop hA1
  · exact .done _ hD

end

end

end ProverAsm.Layout.X64.Build
