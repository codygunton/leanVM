module

public import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
public import ProverAsm.Bus.X64.Products.VMessage.Search.Steps
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState

/-!
# `vertical::message`'s task: the group's load: what its walks start from

The definitions and facts of `Steps` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bsub)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The slots' lanes are the group `G`'s limbs: slot `s` lane `i` is limb `s % 3` of lane `i` of
vector `s / 6`'s half `s % 6 / 3`. -/
def Slots (G : Vertical.Group) (g : Nat → BitVec 64) : Prop :=
  ∀ s < 48, ∀ i < 4, g (100 + 4 * s + i) = lwk (s % 3) (gv G (s / 6) (s % 6 / 3) i)

/-- The slots' loads, as `σSlots` gives them. -/
def slotsLookup (r o : Nat) : Bool :=
  (List.range 48).all fun s => (List.range 4).all fun i =>
    (σSlots r o).lookup (100 + 4 * s + i) == some (.load r (o + slotOff s i) 8)

end

public section

theorem slotsLookup_8 : slotsLookup 8 0 = true := by decide +kernel

theorem slots_lookup {r o : Nat} (h : slotsLookup r o = true) {s i : Nat} (hs : s < 48) (hi : i < 4) :
    (σSlots r o).lookup (100 + 4 * s + i) = some (.load r (o + slotOff s i) 8) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h s (List.mem_range.mpr hs)) i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp this

theorem σSlots_keys {r o : Nat} : ∀ q ∈ σSlots r o, 32 ≤ q.1 ∧ q.1 < 300 := by
  intro q hq
  simp only [σSlots, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  obtain ⟨s, hs, i, hi, rfl⟩ := hq
  simp only
  omega

/-- A group's lane: row `64 j + 8 (4 h + i) + v` of the table. -/
theorem gv_load (values : Array E) (j v h i : Nat) (hv : v < 8) (hh : h < 2) (hi : i < 4) :
    gv (Vertical.load values j) v h i = values.getD (64 * j + (8 * (4 * h + i) + v)) 1 := by
  simp only [gv, hv, dite_true, lane8, show 4 * h + i < 8 by omega, Vertical.load, Vertical.loadRuns]

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

/-- The local area's 16-alignment. -/
theorem al16_ok {c : Cut2} (hc : c.rs.take 8 = baseRs) {g : Nat → BitVec 64} {d : MachineData}
    (h21 : (g 21).toNat % 64 = 0) :
    ∀ q ∈ al16, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [al16, alignFact, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
  have hb : (c.envAt k g d).base 6 = g 21 := by
    rw [ProverAsm.Bus.X64.FoldWindow.base_rs (rs := baseRs) hc (by decide)]; rfl
  rw [hb, ProverAsm.Bus.X64.ProductsInto.band, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    BitVec.toNat_and, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end

end ProverAsm.Bus.X64.Products.VMessage
