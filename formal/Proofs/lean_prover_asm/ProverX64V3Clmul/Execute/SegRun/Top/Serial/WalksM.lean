module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public import ProverX64V3Clmul.Execute.Ends.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the walks from a mark to the second call

- `mkA` (66): at a mark. Three windows: the plan's `at` entry of the pc (ghost 48), the pc's list
  (50), the mark's stream (54), each by its alias. The code reads the stream's entries' pointer and
  length.
- `mkB` (84): past the reads of the stream, whose record the call may write. No window.

The walk from `mkA` stops at `mkB` and before its three panics (4939, 4853, 4943); the walk from
`mkB` calls `walk::<Mem>`, which returns at `w2` (98).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- The list's offset in the lists: `32 (at[pc] - 1)`. -/
def mkOff : Sym := .bin .shl .W64 (.bin .sub .W64 (.load 13 0 4) (.lit 1)) (.lit 5)

/-- Five times the mark. -/
def mkFive : Sym :=
  .bin .add .W64 (.load 14 24 4) (.bin .mul .W64 (.load 14 24 4) (.lit 4))

/-- The windows' addresses. -/
def mkAl : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 40) (.bin .mul .W64 (lo32 47) (.lit 4)), 13, 0),
    (.bin .add .W64 (.var 43) mkOff, 14, 0),
    (.bin .add .W64 (.var 52) (.bin .mul .W64 mkFive (.lit 8)), 15, 0)]

/-- The `Run`'s words the code reads: `pc` and `fp`, the streams' `Vec`, `next_free`. -/
def mkW : List Write :=
  [⟨4, 272, 8, .var 47⟩, ⟨4, 8, 8, .var 52⟩, ⟨4, 16, 8, .var 53⟩, ⟨4, 280, 8, .var 58⟩]

/-- `mkA`'s registers: the `at` table, the pc, the `Mem`, the `Run`. -/
def mkR : List (Reg64 × Sym) :=
  [(.rax, .var 40), (.rbx, lo32 47), (.r13, .ptr 3 0), (.r15, .ptr 4 0)]

/-- At a mark. -/
def mkA : Cut2 :=
  sc 66 mkR mkW (rs := [(48, 4), (50, 28), (54, 40)]) (al := mkAl) (ro := [13, 14, 15]) (ret := 98)

/-- Past the reads of the stream. -/
def mkB : Cut2 :=
  sc 84 [(.rbx, lo32 47), (.r12, .var 51), (.r13, .ptr 3 0), (.r14, .var 55), (.r15, .ptr 4 0)]
    [⟨0, 120, 8, .var 56⟩, ⟨4, 272, 8, .var 47⟩, ⟨4, 280, 8, .var 58⟩] (ret := 98)

/-- `mkB`'s ghosts: the mark, the stream's entries' pointer and length. -/
def mkσ : List (Nat × Sym) := [(51, .load 14 24 4), (55, .load 15 16 8), (56, .load 15 24 8)]

/-- What `mkA`'s leaf writes. -/
def limA : List (Nat × Nat × Nat) := [(0, 120, 128)]

/-- What the call's leaf writes: the return address, `next_free`, the stop. -/
def limB : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 88, 96), (0, 1752, 1776)]

/-- What the call writes of the template's regions. -/
def walkLim : List (Nat × Nat × Nat) := [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]

/-- `w2`'s ghosts from the call's memory: the result's words, the `Run`'s. -/
def resM2 : List (Nat × Nat × Nat) :=
  [(0, 1032, 59), (0, 1040, 60), (4, 272, 61), (4, 280, 62), (4, 8, 63), (4, 16, 64)]

end

sym_walk wMkA := run code jt [84, 4853, 4939, 4943] mkA.i mkA.S
sym_walk wMkB := run code jt [98] mkB.i mkB.S

public section

/-- `mkA`'s leaf at `mkB`. -/
theorem mkA_leaf : writesWithin wMkA.S3 limA = true ∧ wMkA.S3.reg .rsp = some (.ptr 0 8) ∧
    edgeOk2 mkσ mkA mkB 13 wMkA.S3 limA = true ∧
    (mkA.dirty ++ limA).all (covered mkσ [] mkA mkB) = true := by
  decide +kernel

/-- `mkB`'s call leaf. -/
theorem mkB_leaf : WalkRegs wMkB.S0 ∧ writesWithin wMkB.S0 limB = true ∧
    Ends.writesWords wMkB.S0.mem [(0, 1752, 4, .lit 2), (0, 1756, 4, lo32 47),
      (0, 1760, 4, .un .trunc .W32 (.var 51)), (0, 1768, 8, .lit 1)] = true ∧
    callOk2 [] [] resM2 mkB w2 13 wMkB.S0 [(0, 0, 2400)] walkLim [] = true ∧
    (mkB.dirty ++ [(0, 0, 2400)] ++ walkLim).all (covered [] (exOf [] resM2) mkB w2) = true := by
  decide +kernel

theorem limB_fr : Prep.FrLim limB := by decide

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf at a template without windows**, from any template of the serial part: the ghosts it
binds are its own (`hσ`), its edge and its dirty ranges are checked (`hok`, `hcv`). -/
theorem sc_next (hL : Layout c) (hg : BaseG c it g) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write}
    (hBe : B = sc i' regs' words' (ret := ret')) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    (hok : edgeOk2 σs A B 13 S lim = true)
    (hcv : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hpc : st'.pc = Host.addrOf (c.k + i'))
    (hP : P' (gOf σs (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 frameSize (Out c) NoH B P' (gOf σs (A.envAt c.k g st.data)) st' c.rel ∧
      BaseG c it (gOf σs (A.envAt c.k g st.data)) := by
  have hg' : BaseG c it (gOf σs (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hRB : ∀ r < 13, (B.envAt c.k (gOf σs (A.envAt c.k g st.data)) st'.data).regions[r]? =
      (baseRegions c)[r]? := fun r _ ↦ by
    show (B.regions _)[r]? = _
    rw [hBe, hg'.regions i' regs' words' [] [] [] [] [] ret' [] [] [], List.map_nil, List.append_nil]
  refine ⟨hA.next hm (by rw [hBe]; exact hpc) hok
    (fresh2_none (by rw [hBe]; exact Nat.le_refl _)) (fun q hq ↦ by rw [hBe] at hq; cases hq)
    (fun q hq ↦ ?_)
    (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcv fun _ h ↦ h) hP, hg'⟩
  have hq' : q ∈ spillAligned ++ [] := by rw [hBe] at hq; exact hq
  rw [List.append_nil] at hq'
  exact spill_ok hg' hL ((hRB 0 (by decide)).trans rfl) ((hRB 10 (by decide)).trans rfl)
    ((hRB 11 (by decide)).trans rfl) q hq'

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
