module

public import ProverAsm.Bus.X64.VFold.G3SearchState
public meta import ProverAsm.Bus.X64.VFold.G3SearchState

/-!
# `vertical::fold`'s task: the fold's setup: what its walks start from

The definitions and facts of `Fz` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- The edge from `fo` to `fz`: the challenge's 24 words (region 11), ghosts 60 to 83. -/
def σFz : List (Nat × Sym) := (List.range' 60 24).map fun y => (y, .load 11 (8 * (y - 60)) 8)

/-- A walk writes none of the 1536 bytes at `o` of the local area. -/
def noW (o : Nat) (Sy : SState) : Bool :=
  (List.range 1536).all fun j => findWrite 8 (o + j) Sy.mem == none

theorem noW_get {o : Nat} {Sy : SState} (h : noW o Sy = true) {j : Nat} (hj : j < 1536) :
    findWrite 8 (o + j) Sy.mem = none := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp this

/-- A staged group's word is a cut's word. -/
theorem sgW_mem {o b q : Nat} (hq : q < 192) {ws : List Write} (h : sgW o b ⊆ ws) :
    (⟨8, o + 8 * q, 8, .var (b + q)⟩ : Write) ∈ ws :=
  h (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)

theorem σFz_lookup {q : Nat} (hq : q < 24) : σFz.lookup (60 + q) = some (.load 11 (8 * q) 8) := by
  unfold σFz
  rw [lookup_range' 24 60 (60 + q) (by omega) (by omega), Nat.add_sub_cancel_left]

theorem σFz_none {j : Nat} (hj : j < 60) : σFz.lookup j = none := by
  unfold σFz
  exact lookup_range'_lt 24 60 j hj

/-- A staged group's words in memory, at the local area `l`'s `o`: block `v`'s word `(k, j)` at
`o + 8 (12 v + 4 k + j)`, its bytes `w v k j`'s. -/
def StagedAt (d : DataMem) (l : BitVec 64) (o : Nat) (w : Fin 16 → Fin 3 → Fin 4 → BitVec 64) : Prop :=
  ∀ (v : Fin 16) (k : Fin 3) (j : Fin 4), ∀ t < 8,
    d.get? (l + BitVec.ofNat 64 (o + 8 * (12 * v.val + 4 * k.val + j.val)) + BitVec.ofNat 64 t) =
      some (Sym.byteOf (w v k j) t)

/-- After the challenge's setup and `memset` (`fz`): `Ph`, the challenge's words (ghosts 60 to 83),
input groups `2 g` and `2 g + 1` staged in memory at 5632 and 7168, zeros at 1664. -/
structure Pfz [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  ch : ∀ q < 24, g (60 + q) = word m0.dmem (envW m0 5 + BitVec.ofNat 64 (8 * q))
  st1 : ∃ w, StagedAt d.dmem (g 23) 5632 w ∧ groupOf w = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)
  st2 : ∃ w, StagedAt d.dmem (g 23) 7168 w ∧
    groupOf w = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1)
  zero : ∀ j < 1536, d.dmem.get? (g 23 + BitVec.ofNat 64 (1664 + j)) = some 0

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

end

end

end ProverAsm.Bus.X64.VFold
