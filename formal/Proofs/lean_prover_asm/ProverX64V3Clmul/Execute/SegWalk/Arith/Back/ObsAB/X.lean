module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A3

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' exits

At `get(k)`'s entry (`XK`, 7713) and `reads`' (`XR`, 8895), the machine after both observes
(`QX`): `KPre` (`exitK`), `ReadsPre` (`exitR`). `a`'s state code is in ghost 64 (`XJ`), at
`64(%rsp)` and in EDX.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- `a`'s state code in ghost 64's low byte. -/
def XJ (r : PC) (g : Nat → BitVec 64) : Prop :=
  (g 64).toNat % 256 = stateCode (r.s.observe r.aa).1.state

/-- The machine after `written(a)`. -/
def sA (r : PC) : SegMem GPow := (r.s.observe r.aa).2

/-- **At the exits**: `MulMid` after both observes, `a`'s code in ghost 64. -/
def QX [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) d ∧ XJ r g

/-- **`ObsABSpec`'s end**. -/
def TX [Host] (ρ : RunCfg) (k : Nat) (r : PC) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 8895) ∧ hasA r.s r.aa = hasB r.s r.aa r.ab ∧
    ReadsPre r.c false r.aa r.ab r.ac (obsAB r.s r.aa r.ab) st.data) ∨
  (st.pc = Host.addrOf (k + 7713) ∧ hasA r.s r.aa ≠ hasB r.s r.aa r.ab ∧
    KPre r.c r.aa r.ab r.ac (obsAB r.s r.aa r.ab) (hasA r.s r.aa) st.data) ∨
  ρ.Stp st

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem stateCode_two (x : CellState) : stateCode x = 2 ↔ x = .written := by
  cases x <;> decide

omit [Host] in
theorem hasA_iff (r : PC) : hasA r.s r.aa = true ↔ (r.s.observe r.aa).1.state = .written := by
  unfold hasA; cases (r.s.observe r.aa).1.state <;> decide

/-- A cut's R10 is the segment. -/
theorem AtP.r10 {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : AtP k r B Q g st)
    {more : List (Nat × Nat)} (hBk : CutOk B more) (hg : r.Gh g)
    (h : B.S.reg .r10 = some (.ptr 1 0)) : reg st.data .r10 = r.c.sa := by
  show st.data.regs.get64 .r10 = _
  rw [hA.m.regs .r10 _ h]
  show (B.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
  rw [PC.base1 hBk.rs hg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **At `XK`**: `KPre`. -/
theorem exitK (hA : AtP k r XK (QX r) g st) (hne : hasA r.s r.aa ≠ hasB r.s r.aa r.ab) :
    TX ρ k r st := by
  obtain ⟨hg, M, hx⟩ := hA.p
  have h10 : XK.S.reg .r10 = some (.ptr 1 0) := by decide +kernel
  have hdx : XK.S.reg .rdx = some (.un .trunc .W32 (.var 64)) := by decide +kernel
  have hw : ⟨0, 72, 4, .un .trunc .W32 (.var 64)⟩ ∈ XK.S.known := by decide +kernel
  have hb := hA.m.known _ hw 0 (by decide)
  rw [PC.base0 XK_ok.rs hg] at hb
  rw [show r.c.R - 8#64 + BitVec.ofNat 64 (72 + 0) = r.c.R + 64#64 from
    ProverX64V3Clmul.Execute.SegWalk.FrameAddress.sub8_add _ _ (by decide)] at hb
  have hbyte : (Sym.byteOf ((Sym.un .trunc .W32 (.var 64)).eval (XK.envAt k g st.data)) 0).toNat =
      (g 64).toNat % 256 := by
    simp only [Sym.byteOf, Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
      Nat.pow_zero, Nat.mul_zero, Nat.div_one]
    show (g 64).toNat % 2 ^ 32 % 2 ^ 64 % 256 = _
    omega
  refine .inr (.inl ⟨hA.pc, hne, { M with
    r10 := hA.r10 XK_ok hg h10
    code := ⟨_, wordAt1_of hb, ?_, ?_⟩ }⟩)
  · rw [hbyte]
    show (st.data.regs.get64 .rdx).toNat % 256 = _
    rw [hA.m.regs .rdx _ hdx]
    simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
    show (g 64).toNat % 2 ^ 32 % 2 ^ 64 % 256 = _
    omega
  · rw [hbyte, hx, stateCode_two, hasA_iff]

/-- **At `XR`**: `ReadsPre`. -/
theorem exitR (hA : AtP k r XR (QX r) g st) (heq : hasA r.s r.aa = hasB r.s r.aa r.ab) :
    TX ρ k r st := by
  obtain ⟨hg, M, -⟩ := hA.p
  have h10 : XR.S.reg .r10 = some (.ptr 1 0) := by decide +kernel
  exact .inl ⟨hA.pc, heq, { M.toMid with
    aaW := M.aaW
    abW := M.abW
    r10 := hA.r10 XR_ok hg h10
    r12 := M.r12
    rbp := M.rbp
    nbump := M.nbump
    fit := M.fit }⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
