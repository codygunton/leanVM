module

public import ProverAsm.Bus.X64.Balance.Decompose.OModel
public import ProverAsm.Bus.X64.Balance.Decompose.OMul
public import ProverAsm.Bus.X64.Balance.Decompose.Owned
public import ProverAsm.Bus.X64.Balance.Decompose.KLoop
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `decompose_prove`'s owned blocks: the facts at the cuts

`OwQ`: what each cut from the allocation of the selector's bits on has: the blocks loop's facts (`BlkFacts`, the forms and the jobs so far `acc`), the owner, and the ghosts of the block: 98 its table, 93 `κ`, 99 the
table's first column, 101 the selector. The bits' buffer (ghost 100) is a block of its own, written here: `oW`. `SelQ n`: its first `n` bits are there. `HiQ`: `eq_hi`'s limbs at ghosts 105 to 107.

States: `PA` after the allocation, `PSel` with the buffer, `PP2` at a pair of bits, `PSo` at a last bit, `PE` with `eq_hi`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The selector's bits' block, `24 (μ - κ)` bytes at ghost 100: none for no bits. -/
def selB (a : BalanceArgs) (s b : Nat) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := if selLen a s b = 0 then [] else [(g 100, 24 * selLen a s b)]

/-- The blocks that an owned block writes: the jobs', the selector's bits'. -/
def oW (a : BalanceArgs) (s b : Nat) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := jobsW g ++ selB a s b g

/-- The forms and the jobs at an owned block's start. -/
abbrev acc0 (a : BalanceArgs) (s b : Nat) (r : List E × E × List E) (cs : List ColumnClaim) : Array BusForm × List (Nat × Nat) := blocksRun a r s cs b

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (o : Origin)

/-- **In an owned block `b` of side `s`**, the forms and the jobs `acc`: the block's owner and the ghosts of the block. -/
def OwQ (s b : Nat) (acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  BlkFacts m0 a s b acc r cs L g d ∧ (sideOwners a s).getD b none = some (ownT a s b, ownC a s b) ∧ (g 98).toNat = ownT a s b ∧ (g 93).toNat = (blkOf a s b).kappa ∧
    (g 99).toNat = ownC a s b ∧ (g 101).toNat = blkSel a s b

/-- **The selector's first `n` bits**, in the buffer at ghost 100 (dangling for no bits), their count at 102. -/
def SelQ (s b n : Nat) (acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OwQ m0 a s b acc r cs L g d ∧ (g 102).toNat = selLen a s b ∧ EsAt d.dmem (g 100) ((selBits (blkSel a s b) (selLen a s b)).take n)

/-- **`eq_hi`**: its limbs at ghosts 105 to 107. -/
def HiQ (s b : Nat) (r : List E × E × List E) (g : Nat → BitVec 64) : Prop := ∀ l < 3, g (105 + l) = lw (eqHi a r s b) l

/-- **After the allocation of the selector's bits** (`cA s`): refused (ghost 100 zero), or the buffer among the written blocks. -/
def PA (s b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 100 = 0 ∧ Host.refuses) ∨ g 100 ≠ 0 ∧ PSide rt S σ0 m0 a o s (oW a s b) (OwQ m0 a s b (acc0 a s b)) g d

/-- **The selector's first `n` bits written.** -/
def PSel (s b n : Nat) : (Nat → BitVec 64) → MachineData → Prop := PSide rt S σ0 m0 a o s (oW a s b) (SelQ m0 a s b n (acc0 a s b))

/-- **At the bits `i`, `i + 1`** (`cP2 s`): `i` even (ghost 104), below the bits' even count (134); their slots at 103, 32 bytes below 109. -/
def PP2 (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => SelQ m0 a s b i (acc0 a s b) r cs L g d ∧ (g 104).toNat = i ∧ i % 2 = 0 ∧ i + 2 ≤ selLen a s b ∧
    (g 134).toNat = 2 * (selLen a s b / 2) ∧ g 109 = off (g 100) (24 * i + 32) ∧ g 103 = off (g 100) (24 * i)

/-- **At the last bit `i`** (`cSo s`), its slot at 103. -/
def PSo (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => SelQ m0 a s b i (acc0 a s b) r cs L g d ∧ (g 104).toNat = i ∧ i + 1 = selLen a s b ∧ g 103 = off (g 100) (24 * i)

/-- **With `eq_hi`**, the forms and the jobs `acc`. -/
def PEq (s b : Nat) (acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => (OwQ m0 a s b acc r cs L g d ∧ (g 102).toNat = selLen a s b) ∧ HiQ a s b r g

end

theorem selB_ghosts {a : BalanceArgs} {s b : Nat} {g g' : Nat → BitVec 64} (h : g' 100 = g 100) : selB a s b g' = selB a s b g := by unfold selB; rw [h]

theorem oW_ghosts {a : BalanceArgs} {s b : Nat} {g g' : Nat → BitVec 64} (h82 : g' 82 = g 82) (h84 : g' 84 = g 84) (h : g' 100 = g 100) : oW a s b g' = oW a s b g := by
  unfold oW; rw [jobsW_ghosts h82 h84, selB_ghosts h]

section
variable {a : BalanceArgs} {m0 : MachineData} {s b : Nat} {acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)} {r : List E × E × List E} {cs : List ColumnClaim}
  {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **`OwQ`** on ghosts that agree below 91 and on the block's, in a memory that keeps the jobs' block and `L`. -/
theorem OwQ.keep (hs : s < 3) (hg : ∀ j < 91, g' j = g j) (h93 : g' 93 = g 93) (h98 : g' 98 = g 98) (h99 : g' 99 = g 99) (h101 : g' 101 = g 101) (hnw : ∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2)
    (hLk : ∀ q, InBlk (jobsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q) (h : OwQ m0 a s b acc r cs L g d) : OwQ m0 a s b acc r cs L g' d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨blkFacts_keep hs hg hnw hLk h1, h2, by rw [h98]; exact h3, by rw [h93]; exact h4, by rw [h99]; exact h5, by rw [h101]; exact h6⟩

/-- The side's `μ` is the point's length, and the block lies within it. -/
theorem BlkFacts.zeta (hL : LayoutBounded a.L) (hs : s < 3) (h : BlkFacts m0 a s b acc r cs L g d) : r.2.2.length = (sideLay a s).mu ∧ (blkOf a s b).kappa ≤ (sideLay a s).mu ∧ (sideLay a s).mu ≤ 64 := by
  have hmu := h.2.2.2.1
  refine ⟨hmu, ?_, ?_⟩
  · rw [blkOf_eq h.1]; exact kappa_le_lay hL hs h.1
  · exact (sideLay_mu hL hs).le.trans (push_mu_le hL)

/-- The bits that are in the buffer are kept with its block. -/
theorem bits_keep {xs : List E} {n : Nat} (hl : xs.length ≤ selLen a s b) (hnw : ∀ x ∈ oW a s b g ++ L, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk (oW a s b g ++ L) q → d'.dmem.get? q = d.dmem.get? q) (h100 : g' 100 = g 100) (h : EsAt d.dmem (g 100) (xs.take n)) : EsAt d'.dmem (g' 100) (xs.take n) := by
  rw [h100]
  have hn : (xs.take n).length ≤ selLen a s b := by rw [List.length_take]; omega
  rcases Nat.eq_zero_or_pos (selLen a s b) with h0 | h0
  · have : xs.take n = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this] at h ⊢
    exact ⟨h.1, fun i hi => absurd hi (by simp)⟩
  · have hm : (g 100, 24 * selLen a s b) ∈ oW a s b g ++ L := List.mem_append_left _ (List.mem_append_right _ (by unfold selB; rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _))
    exact es_in hnw hk (.inr ⟨_, hm, le_rfl, by dsimp only; omega⟩) h

theorem selBits_length (sel n : Nat) : (selBits sel n).length = n := by simp [selBits]

/-- **`SelQ`** likewise, the bits' block kept too. -/
theorem SelQ.keep {n : Nat} (hs : s < 3) (hg : ∀ j < 91, g' j = g j) (h93 : g' 93 = g 93) (h98 : g' 98 = g 98) (h99 : g' 99 = g 99) (h100 : g' 100 = g 100) (h101 : g' 101 = g 101) (h102 : g' 102 = g 102)
    (hnw : ∀ x ∈ oW a s b g ++ L, NoWrap x.1 x.2) (hLk : ∀ q, InBlk (oW a s b g ++ L) q → d'.dmem.get? q = d.dmem.get? q) (h : SelQ m0 a s b n acc r cs L g d) : SelQ m0 a s b n acc r cs L g' d' := by
  have hsub : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
  exact ⟨h.1.keep hs hg h93 h98 h99 h101 (fun x hx => hnw x (hsub x hx)) fun q hq => hLk q (InBlk.mono hsub hq), by rw [h102]; exact h.2.1,
    bits_keep (selBits_length _ _).le hnw hLk h100 h.2.2⟩

/-- `κ`, `μ` and their difference as words. -/
theorem selN_eval [Kraken.Labels] {env : Env} (hv : env.vars = g) {mu kap : Nat} (h56 : (g 56).toNat = mu) (h93 : (g 93).toNat = kap) (hle : kap ≤ mu) : (selN.eval env).toNat = mu - kap := by
  show (BinOp.apply .sub .W64 (env.vars 56) (env.vars 93)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, hv]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h56, h93]

end

end

end ProverAsm.Bus.X64.Balance.Decompose
