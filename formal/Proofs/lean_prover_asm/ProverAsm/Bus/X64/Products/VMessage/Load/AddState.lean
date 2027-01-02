module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Block
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Block

/-!
# `vertical::message`'s task: the group added: what its walks start from

The definitions and facts of `Add` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bmul bshl bult band)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The message the group is added to: `msgAt j`, flushed into its new block if the group's block
is another (`Message::add`'s first step). -/
def preM (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task j : Nat) : Vertical.Message :=
  let m := msgAt values ones eq task j
  if j / 2 ^ shiftOf eq ≠ m.block then { Vertical.Message.flush eq m with block := j / 2 ^ shiftOf eq } else m

/-- The loop's facts at a message `m`: `Bs`, `LoopQ` of `m`, `PH`'s accumulators `m`'s sums. -/
def LPm [Host] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (j : Nat) (m : Vertical.Message) : (Nat → BitVec 64) → MachineData → Prop :=
  PH (fun g d => Bs S m0 g d ∧ LoopQ values ones eq task m0 j m g) (msgN m.sums)

end

public section

/-- **The group added**: `msgAt (j + 1)` is `preM j` with `addTwo`'s sums. -/
theorem msgAt_add {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task j : Nat}
    (hlo : task * Vertical.TASK ≤ j) (hnc : Vertical.covered ones (16 * j) (16 * j + 16) = false) :
    msgAt values ones eq task (j + 1) = { preM values ones eq task j with
      sums := addTwo (Vertical.load values j) (eqF eq j) (preM values ones eq task j).sums } := by
  rw [msgAt_succ hlo, stepM, hnc]
  rfl

/-- `LoopQ` reads a message's block and totals only. -/
theorem LoopQ.sums {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat} {m0 : MachineData}
    {j : Nat} {m : Vertical.Message} {g : Nat → BitVec 64} (h : LoopQ values ones eq task m0 j m g) (s : Msg) :
    LoopQ values ones eq task m0 j { m with sums := s } g :=
  ⟨h.e23, h.e25, h.e26, h.e27, h.e28, h.e31, h.grp, h.r13, h.lo, h.hi, h.blk, h.tot⟩

theorem k0_kinds : kindsOk k0 ksS 8 = true := by decide

/-- `bzhi` by a count below 64: the low bits. -/
theorem bzhi_eq (x : BitVec 64) {s : Nat} (hs : s < 64) :
    BinOp.apply .bzhi .W64 x (BitVec.ofNat 64 s) = BitVec.ofNat 64 (x.toNat % 2 ^ s) := by
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    show s % 2 ^ 64 % 2 ^ 8 = s
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : x.toNat % 2 ^ s < 2 ^ Width.W64.bits :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (show s ≤ 64 by omega))
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- The `SplitEq`'s header's 80 bytes are among the task's inputs. -/
theorem eqh_within (hpre : VMessagePre rt S values ones eq task inp m0) :
    Within inp (envW m0 1) 80 := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  rw [this]
  exact hsp.1.2.1

/-- The shift is below 64. -/
theorem shift_lt (hpre : VMessagePre rt S values ones eq task inp m0) : shiftOf eq < 64 := by
  have := hpre.2.2.2.2.1.2.1
  unfold shiftOf
  omega

end

end

end ProverAsm.Bus.X64.Products.VMessage
