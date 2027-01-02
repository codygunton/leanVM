module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverX64V3Clmul.Mle.EqEval.Site
public import ProverX64V3Clmul.Mle.MleEval.Site
public import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
public import ProverX64V3Clmul.Field.Powers.Loop
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# C1.08: the field sites of four placed bodies, the statement

`C108FieldSites`: five instruction sequences are infixes of the host program at fixed directives of the placed `eq_eval`, `fill_eq_doubling`,
`mle_eval` and `FieldPowers` bodies, and at each the run from that directive computes the field value its covering theorem says:
`ScalarSite` (`eq_eval`'s product, C1.02), `BaseScaleSite` (`mle_eval`'s `mul_base`, C1.02), `RowTailSite` (`mle_eval`'s reductions of a
row's sums), `PackedSite` (`fill_eq_doubling`'s four-lane turn, C1.02) and `PowersReduceSite` (`powers`' reduction of the product's low
limbs, `Powers.edgeA`).
-/

namespace Deployment.C1
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

@[expose] public section

/-- **`eq_eval`'s product at `k + 20`** (`C102Scalar` at the placement `k`): XMM1 and R8 the accumulator `a`, R9 to R11 the factor `b`, XMM0
`G_SPILL`; at `k + 69` XMM1 and R8 hold `a * b`, memory unchanged. -/
def ScalarSite [Host] (k : Nat) : Prop :=
  ∀ (m : MachineData) (a b : ProverAsm.FieldE.F192),
    (m.zmms.get512 .mm1).lane 64 0 = a.c0 → (m.zmms.get512 .mm1).lane 64 1 = a.c1 →
    reg m .r8 = a.c2 → reg m .r9 = b.c0 → reg m .r10 = b.c1 → reg m .r11 = b.c2 →
    (m.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 69) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk ((s.data.zmms.get512 .mm1).lane 64 0)
        ((s.data.zmms.get512 .mm1).lane 64 1) (reg s.data .r8)).toE = a.toE * b.toE)
      ⟨m, Host.addrOf (k + 20)⟩

/-- **`mle_eval`'s `mul_base` at `k + 199`** (`C102BaseScale` at the placement `k`): the coordinate `a` in XMM6 and XMM0, the word `b` in
XMM2, `G_SPILL` in XMM1; at `k + 224` R9, XMM3's high word and R13 hold `a * b`, memory unchanged. -/
def BaseScaleSite [Host] (k : Nat) : Prop :=
  ∀ (m : MachineData) (a : ProverAsm.FieldE.F192) (b : BitVec 64),
    (m.zmms.get512 .mm6).lane 64 0 = a.c0 → (m.zmms.get512 .mm6).lane 64 1 = a.c1 →
    (m.zmms.get512 .mm0).lane 64 0 = a.c2 → (m.zmms.get512 .mm0).lane 64 1 = 0 →
    (m.zmms.get512 .mm2).lane 64 0 = b → (m.zmms.get512 .mm2).lane 64 1 = 0 →
    (m.zmms.get512 .mm1).lane 128 0 = ProverAsm.FieldE.gSpill →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 224) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk (reg s.data .r9)
        ((s.data.zmms.get512 .mm3).lane 64 1) (reg s.data .r13)).toE =
        a.toE * LeanVM.Parameters.ofK (ProverAsm.FieldE.kOf b)) ⟨m, Host.addrOf (k + 199)⟩

/-- **`mle_eval`'s reductions of a row's sums at `k + 139`**: `G_SPILL` in XMM0, the high words `h0, h1` in XMM2 and their top nibbles in
XMM3, `e0, e1` in XMM1, the low words `l0, l1` in XMM4; at `k + 157` XMM2 holds the reductions of `l_j, h_j` and R11 that of `e0, e1`, memory
unchanged. -/
def RowTailSite [Host] (k : Nat) : Prop :=
  ∀ (m : MachineData) (l0 l1 h0 h1 e0 e1 : BitVec 64),
    (m.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill →
    (m.zmms.get512 .mm2).lane 64 0 = h0 → (m.zmms.get512 .mm2).lane 64 1 = h1 →
    (m.zmms.get512 .mm3).lane 64 0 = h0 >>> 60 → (m.zmms.get512 .mm3).lane 64 1 = h1 >>> 60 →
    (m.zmms.get512 .mm1).lane 64 0 = e0 → (m.zmms.get512 .mm1).lane 64 1 = e1 →
    (m.zmms.get512 .mm4).lane 64 0 = l0 → (m.zmms.get512 .mm4).lane 64 1 = l1 →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 157) ∧ s.data.dmem = m.dmem ∧
      (s.data.zmms.get512 .mm2).lane 64 0 = ProverAsm.Field.reduceHalves l0 h0 ∧
      (s.data.zmms.get512 .mm2).lane 64 1 = ProverAsm.Field.reduceHalves l1 h1 ∧
      reg s.data .r11 = ProverAsm.Field.reduceHalves e0 e1) ⟨m, Host.addrOf (k + 139)⟩

/-- **`fill_eq_doubling`'s four-lane turn at `k + 64`** (`C102Packed` at the placement `k`): from the loop's head with `BlockInv` after `q`
blocks, the head again or the loop's end at `k + 160`, `BlockInv` after `q + 1`, the four products and the four fused sums stored. -/
def PackedSite [Host] (k : Nat) : Prop :=
  ∀ old (rk : E) O half B q (d0 : MachineData) (st : MachineState),
    half = 4 * B → q < B → NoWrap O (48 * half) → st.pc = Host.addrOf (k + 64) →
    ProverX64V3Clmul.Mle.FillDbl.BlockInv old rk O half B q d0 st.data →
    Eventually (step1 Host.exe) (fun s =>
      (if q + 1 < B then s.pc = Host.addrOf (k + 64) else s.pc = Host.addrOf (k + 160)) ∧
      ProverX64V3Clmul.Mle.FillDbl.BlockInv old rk O half B (q + 1) d0 s.data ∧
      ∀ j : Fin 4, let i := 4 * q + j.val
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (O + BitVec.ofNat 64 (24 * (half + i))) (old i * rk) ∧
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (O + BitVec.ofNat 64 (24 * i)) (old i + old i * rk)) st

/-- **`powers`' reduction at `k + 85`** (`Powers.edgeA` at the placement `k`): from the cut before the first `vpshufb` (`aC`), the
unreduced product of the power and `x` in the ghosts (`PA`), the run reaches the cut before the second (`bC`, `k + 95`) with the product's
limbs `c0` and `c1` reduced (`PB`). -/
def PowersReduceSite [Host] (k : Nat) : Prop :=
  ∀ (rt : Runtime) (S : Nat) (σ : RtState) (x : ProverAsm.FieldE.F192) (m0 : MachineData) (g : Nat → BitVec 64) (st : MachineState),
    ProverX64V3Clmul.Field.Powers.PowersPre rt S σ x m0 →
    NativeRustcX64.Sym.Cfg.At2 k m0 160 (ProverX64V3Clmul.Field.Powers.Out S σ m0) (ProverX64V3Clmul.Field.Powers.Hh 1)
      ProverX64V3Clmul.Field.Powers.aC (ProverX64V3Clmul.Field.Powers.PA rt S σ x m0) g st (NativeRustcX64.Sym.Cfg.rtRel σ.own) →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', NativeRustcX64.Sym.Cfg.At2 k m0 160 (ProverX64V3Clmul.Field.Powers.Out S σ m0)
      (ProverX64V3Clmul.Field.Powers.Hh 1) ProverX64V3Clmul.Field.Powers.bC (ProverX64V3Clmul.Field.Powers.PB rt S σ x m0) g' st'
        (NativeRustcX64.Sym.Cfg.rtRel σ.own) ∧ g' 28 = g 28) st

/-- **C1.08, the live field sites of four placed bodies.** Each site is an infix of the host program at its directive, and at each the
covering theorem holds at that directive of the placement: `eq_eval`'s product at `ke + 20` (`ScalarSite`), `mle_eval`'s `mul_base` at
`km + 199` (`BaseScaleSite`) and its row reductions at `km + 139` (`RowTailSite`), `fill_eq_doubling`'s four-lane turn at `kd + 64`
(`PackedSite`), `powers`' non-CLMUL reduction at `kp + 85` (`PowersReduceSite`). These are directive cuts in the ingested programs, not
linked byte offsets. Square and Frobenius sites, the packed scaling site and the butterflies are `C108SquareFrobSites`,
`C108PackedScalingSite` and C4's receivers; this inventory does not classify any other site as dead. -/
def C108FieldSites [Host] (ke kd km kp : Nat) : Prop :=
  Placed MultilinearEqEval.code ke → Placed MultilinearFillEqDoubling.code kd →
  Placed MultilinearMleEval.code km → Placed FieldPowers.code kp →
  (ProverX64V3Clmul.Mle.EqEval.mulProg.IsInfixAt Host.prog (ke + 20) ∧ ScalarSite ke) ∧
  (ProverX64V3Clmul.Mle.MleEval.kProg.IsInfixAt Host.prog (km + 199) ∧ BaseScaleSite km) ∧
  (ProverX64V3Clmul.Mle.MleEval.rowTailProg.IsInfixAt Host.prog (km + 139) ∧ RowTailSite km) ∧
  (((MultilinearFillEqDoubling.code.drop 64).take 96).IsInfixAt Host.prog (kd + 64) ∧ PackedSite kd) ∧
  (((FieldPowers.code.drop 85).take 10).IsInfixAt Host.prog (kp + 85) ∧ PowersReduceSite kp)

end

end Deployment.C1
