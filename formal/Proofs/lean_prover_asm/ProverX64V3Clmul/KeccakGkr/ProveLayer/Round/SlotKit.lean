module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotWalk
import ProverAsm.Heavy

/-!
# The slots of the fold's dispatch: numbers, blocks, what the steps keep (x86-64)

- `bytes640`, `and_mask2`, `mod4_apply`: the numbers that the code computes from the number of threads `T`;
- `threads_room`: the workers' array of `24` bytes a thread in a live block bounds `T`;
- `LRun.sub`: the run holds fewer blocks; `LRun.topoReg`, `LRun.itReg`: `TOPOLOGY` and `IN_TASK` as regions of a walk;
- `FoldE`: the job's environment in the frame, without the registers of `FoldD`; `FoldE.eff`: a stretch keeps it that writes none of its words.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

public section

/-! ## Numbers -/

/-- **With the workers' array in less than `2 ^ 56` bytes, the slots' bytes are fewer than `2 ^ 63`.** -/
theorem threads_room {σ : RtState} {p wp : BitVec 64} {T : Nat} {d : DataMem} (h : 2 ≤ T → PoolLive σ p wp T d) (hb : ∀ b ∈ σ.live, b.2 < 2 ^ 56) : 640 * T < 2 ^ 63 := by
  by_cases hT : 2 ≤ T
  · have := hb _ (h hT).2.1
    have e : workerBytes = 24 := rfl
    simp only [e] at this
    omega
  · omega

theorem shl7 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (n * 2 ^ 7) := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, show NativeRustcX64.Sym.shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- `128 x`, and four times it again. -/
theorem bytes640 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) + BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = BitVec.ofNat 64 (640 * n) := by
  rw [shl7, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

/-- `5 x`, times `128`. -/
theorem slot640 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n + BitVec.ofNat 64 n * BitVec.ofNat 64 4) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (640 * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, shl7]
  exact congrArg _ (by omega)

/-- The count of the loop that takes four slots a turn. -/
theorem and_mask2 {x : Nat} (hx : x < 2 ^ 54) : BitVec.ofNat 64 x &&& BitVec.ofNat 64 18014398509481980 = BitVec.ofNat 64 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by decide), nat64 (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18014398509481980 : Nat) = (2 ^ 52 - 1) * 2 ^ 2 by decide, show 4 * (x / 4) = (x / 2 ^ 2) * 2 ^ 2 by rw [Nat.mul_comm]; rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases h : 2 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    by_cases h54 : i < 54
    · simp [h, show i - 2 < 52 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h]

theorem mod4_apply (n : Nat) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n % 4) := by
  simp only [BinOp.apply, UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl32_7 {n : Nat} (h : n < 4) : BinOp.apply .shl .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) + BinOp.apply .shl .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = BitVec.ofNat 64 (640 * n) := by
  interval_cases n <;> rfl

theorem decNat {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) : decide (BitVec.ofNat 64 n = BitVec.ofNat 64 m) = decide (n = m) :=
  decide_eq_decide.mpr ⟨fun e ↦ by rw [← nat64 hn, ← nat64 hm, e], fun e ↦ by rw [e]⟩

/-- A 32-bit register's test against zero. -/
theorem eax0 (x : BitVec 64) : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  show (((x.setWidth 32 &&& x.setWidth 32).setWidth 64).setWidth 32 == (0#64).setWidth 32) = _
  rw [BitVec.and_self, show ((x.setWidth 32).setWidth 64).setWidth 32 = x.setWidth 32 by simp, show (0#64).setWidth 32 = (0 : BitVec 32) from rfl]
  rfl

end

public section

/-! ## The run -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {r : Nat}

/-- **The run holds fewer blocks too.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.sub (h : LRun c lines bl sp pf pv σ m) (hs : bl'.Sublist bl) : LRun c lines bl' sp pf pv σ m :=
  { h with blocks := fun b hb ↦ h.blocks b (hs.subset hb), blApart := h.blApart.sublist hs, blOff := fun b hb ↦ h.blOff b (hs.subset hb) }

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.sub (h : Base c lines bl sp pf pv σ r m) (hs : bl'.Sublist bl) : Base c lines bl' sp pf pv σ r m := ⟨h.rsp, h.rbp, h.df, h.saved, h.run.sub hs⟩

/-- A byte that the dispatches share is kept. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.pub_keep (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {q : BitVec 64} (hq : ProverX64V3Clmul.Runtime.PubBytes c.X.it c.X.cell q) : Keep c σ m.dmem q := by
  have hs : c.X.Shared lines m.dmem q := .inr (.inl hq)
  exact ⟨h.disp.mapped q hs, (h.disp.own q hs).1, fun h' ↦ h.stackX q (.inl (he.stk_ret h')) hs⟩

/-- **`TOPOLOGY` as a region of a walk.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.topoReg (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) : Reg1 c.dc m (addrOf topologyLabel, 20) :=
  (h.lst he hr hdf).regX (by decide) h.disp.pub.topoNw fun q hq ↦ h.pub_keep he (.inl (.inl hq))

/-- **`IN_TASK` as a region of a walk.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.itReg (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) : Reg1 c.dc m (c.X.it, 1) :=
  (h.lst he hr hdf).regX (by decide) (show c.X.it.toNat + 1 ≤ 2 ^ 64 by have := c.X.it.isLt; omega) fun q hq ↦ h.pub_keep he (.inr (.inl hq))

end

end

@[expose] public section

/-- **The job's environment** in the frame, as in `FoldD`, which adds two registers. Conditions not shown together. -/
structure FoldE [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop extends FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m where
  tasks : FW m0 m 1976 (taskN tw ch) ∧ FW m0 m 192 (taskN tw ch)
  groups : FW m0 m 1464 ((nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4) ∧ FW m0 m 352 ((nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4)
  dstP : FW m0 m 1032 (half a (!h)).1.toNat
  caps : FW m0 m 1984 (lf m0 1976).toNat ∧ FW m0 m 1992 (lf m0 1720).toNat ∧ FW m0 m 2000 (lf m0 1456).toNat ∧ FW m0 m 2008 (lf m0 1248).toNat ∧ FW m0 m 2016 a.pads.1.toNat ∧ FW m0 m 2024 9600 ∧
    FW m0 m 2032 (lf m0 1136).toNat ∧ FW m0 m 2040 (lf m0 1008).toNat ∧ FW m0 m 2048 (lf m0 1464).toNat ∧ FW m0 m 2056 (lf m0 1032).toNat
  outer : FW m0 m 1856 (lf m0 23).toNat ∧ FW m0 m 1864 (lf m0 1456).toNat ∧ FW m0 m 5312 (lf m0 1856).toNat ∧ FW m0 m 5320 (lf m0 23).toNat ∧ FW m0 m 5328 (lf m0 1984).toNat

/-- The frame's ranges that it speaks of. -/
abbrev feR : List (Nat × Nat) := fcR ++ [(1976, 2064), (192, 200), (1464, 1472), (352, 360), (1032, 1040), (1856, 1872), (5312, 5336)]

/-- The blocks that a fold holds, and the objects whose bytes the facts speak of. -/
abbrev foldBl (a : LayerArgs) (i : Nat) (P : Ptrs3) (ch : E) (tw : TailStateW) (pw eb : BitVec 64) : List Region := (eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length
abbrev foldK (a : LayerArgs) (i : Nat) (P : Ptrs3) (ch : E) (tw : TailStateW) (pw eb : BitVec 64) : List Region := (eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: allK a P

end

public section

variable [Host] {S : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW}
  {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState} {pw eb : BitVec 64} {m m' : MachineData}

theorem FoldD.toE (H : FoldD rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m := ⟨H.toFoldC, H.tasks, H.groups, H.dstP, H.caps, H.outer⟩

theorem FoldE.eff (H : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) W m.dmem m'.dmem) (hW : offR feR W = true)
    (hB : Base (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ' 16 m') : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb m' := by
  have hd : Same (FrB m0 feR) m.dmem m'.dmem := E.fr hW
  have t : ∀ {o v : Nat}, inR feR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  have C : FoldC rt S a i m0 lines P h x ch tw padsW sp pf pv σ' pw eb m' :=
    FoldC.effT H.toFoldC E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)) hB
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H.caps
  obtain ⟨o1, o2, o3, o4, o5⟩ := H.outer
  exact ⟨C, ⟨t (by decide) H.tasks.1, t (by decide) H.tasks.2⟩, ⟨t (by decide) H.groups.1, t (by decide) H.groups.2⟩, t (by decide) H.dstP,
    ⟨t (by decide) c1, t (by decide) c2, t (by decide) c3, t (by decide) c4, t (by decide) c5, t (by decide) c6, t (by decide) c7, t (by decide) c8, t (by decide) c9, t (by decide) c10⟩,
    t (by decide) o1, t (by decide) o2, t (by decide) o3, t (by decide) o4, t (by decide) o5⟩

end

#guard_axioms FoldE.eff
#guard_axioms threads_room

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
