module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltSize
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The number of leaves of a side in `leaf::prove_balance` (directives 915 to 1065)

- `SideAt l`: the head of side `l` (915). `SumAt l`: what its three loops have: the side's blocks are to come, and its words are in the frame and in the registers.
- `side_head`: from the head to the first loop, or past the blocks (1190) where the side has none.
- `SumB`, `SumC`, `SumD`: the heads of the loops, sixteen blocks, four blocks and one block a round, `i` blocks summed. `sumB_all`, `sumC_all`, `sumD_all`: the loops.
- `BlkAt l b`: the head of block `b` (1065). `SideEnd l`: past the blocks (1190). `side_sum`: from the head to one of the two.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_eq] $(l)?)

@[expose] public section

/-- The literals that the loops over the sides and the blocks hold: the most terms of an allocation and 1. -/
def capW : BitVec 64 := BitVec.ofNat 64 192153584101141162

section
variable [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (cols : BitVec 64) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat)

/-- **The head of side `l`** (directive 915): the blocks of the sides before it are made. -/
structure SideAt (l : Nat) (m : MachineData) : Prop where
  blt : Blt c F s sp lines cols (lensN c.a s l) (front c.a s l 0) buf T [] m
  r9 : reg m .r9 = capW
  r10 : reg m .r10 = BitVec.ofNat 64 1
  r11 : reg m .r11 = BitVec.ofNat 64 (64 * l)
  r14 : reg m .r14 = BitVec.ofNat 64 l

/-- **In the sum of the sizes of side `l`'s blocks.** -/
structure SumAt (l : Nat) (m : MachineData) : Prop where
  at_ : SideAt c F s sp lines cols buf T l m
  pos : 0 < (sideBlks c.a l).length
  w104 : FW c m 104 (F.sideW l).toNat
  beta : BytesAt m.dmem (bf c.m0 1136) (sideBeta s.beta l).toBytes
  rax : reg m .rax = BitVec.ofNat 64 (sideBlks c.a l).length
  rbx : reg m .rbx = sidePtr c l
  r12 : reg m .r12 = BitVec.ofNat 64 16
  r15 : reg m .r15 = bf c.m0 (1296 + 32 * l)

/-- **The loop over sixteen blocks** (directive 955), `i` of them summed: the rest `rm n 16` is for the next loops. -/
structure SumB (l i : Nat) (m : MachineData) : Prop where
  at_ : SumAt c F s sp lines cols buf T l m
  range : i + 16 + rm (sideBlks c.a l).length 16 ≤ (sideBlks c.a l).length ∧ i % 16 = 0
  rsi : reg m .rsi = off (sidePtr c l) (40 * i + 624)
  rdx : reg m .rdx = BitVec.ofNat 64 (rm (sideBlks c.a l).length 16)
  r8 : reg m .r8 = BitVec.ofNat 64 ((sideBlks c.a l).length - i)
  rcx : reg m .rcx = BitVec.ofNat 64 ((sideBlks c.a l).length - rm (sideBlks c.a l).length 16)
  lan : Lan4 (m.zmms.get512 .mm0) ∧ Lan4 (m.zmms.get512 .mm1) ∧ Lan4 (m.zmms.get512 .mm2) ∧ Lan4 (m.zmms.get512 .mm3)
  sum : lsum (m.zmms.get512 .mm0) + lsum (m.zmms.get512 .mm1) + lsum (m.zmms.get512 .mm2) + lsum (m.zmms.get512 .mm3) = BitVec.ofNat 64 (sumK c.a l i)
  mask : Lits [63, 63, 63, 63] (m.zmms.get512 .mm10) ∧ Lits [1, 1, 1, 1] (m.zmms.get512 .mm11)

/-- **The loop over four blocks** (directive 1026), `i` of them summed. -/
structure SumC (l i : Nat) (m : MachineData) : Prop where
  at_ : SumAt c F s sp lines cols buf T l m
  range : i + 4 + rm (sideBlks c.a l).length 4 ≤ (sideBlks c.a l).length ∧ i % 4 = 0
  rsi : reg m .rsi = off (sidePtr c l) (40 * i + 144)
  rdx : reg m .rdx = BitVec.ofNat 64 (i + rm (sideBlks c.a l).length 4) - BitVec.ofNat 64 (sideBlks c.a l).length
  rcx : reg m .rcx = BitVec.ofNat 64 ((sideBlks c.a l).length - rm (sideBlks c.a l).length 4)
  lan : Lan4 (m.zmms.get512 .mm0)
  sum : lsum (m.zmms.get512 .mm0) = BitVec.ofNat 64 (sumK c.a l i)
  mask : Lits [63, 63, 63, 63] (m.zmms.get512 .mm4) ∧ Lits [1, 1, 1, 1] (m.zmms.get512 .mm5)

/-- **The loop over one block** (directive 1052), `i` of them summed. -/
structure SumD (l i : Nat) (m : MachineData) : Prop where
  at_ : SumAt c F s sp lines cols buf T l m
  range : i < (sideBlks c.a l).length
  rcx : reg m .rcx = off (sidePtr c l) (40 * i + 24)
  rdx : reg m .rdx = BitVec.ofNat 64 ((sideBlks c.a l).length - i)
  rsi : reg m .rsi = BitVec.ofNat 64 (sumK c.a l i)

/-- What the frame has of side `l` while its blocks are made: the layout's address, the weights', the end of the blocks, `β`. -/
structure SideK (l : Nat) (m : MachineData) : Prop where
  w64 : FW c m 64 (bf c.m0 (1296 + 32 * l)).toNat
  w104 : FW c m 104 (F.sideW l).toNat
  w232 : FW c m 232 (off (sidePtr c l) (40 * (sideBlks c.a l).length)).toNat
  beta : BytesAt m.dmem (bf c.m0 1136) (sideBeta s.beta l).toBytes

/-- **The head of block `b` of side `l`** (directive 1065): the blocks before it are made, and the side's number of leaves is stored. -/
structure BlkAt (l b : Nat) (m : MachineData) : Prop where
  blt : Blt c F s sp lines cols (lensN c.a s (l + 1)) (front c.a s l b) buf T [] m
  side : SideK c F s l m
  range : b < (sideBlks c.a l).length
  r9 : reg m .r9 = capW
  r10 : reg m .r10 = BitVec.ofNat 64 1
  r11 : reg m .r11 = BitVec.ofNat 64 (64 * l)
  r12 : reg m .r12 = BitVec.ofNat 64 16
  r14 : reg m .r14 = BitVec.ofNat 64 l
  r15 : reg m .r15 = bf c.m0 (1296 + 32 * l)
  rbp : reg m .rbp = BitVec.ofNat 64 b
  rbx : reg m .rbx = off (sidePtr c l) (40 * b)

/-- **Side `l` is done** (directive 1190). -/
structure SideEnd (l : Nat) (m : MachineData) : Prop where
  blt : Blt c F s sp lines cols (lensN c.a s (l + 1)) (front c.a s l (sideBlks c.a l).length) buf T [] m
  r9 : reg m .r9 = capW
  r10 : reg m .r10 = BitVec.ofNat 64 1
  r11 : reg m .r11 = BitVec.ofNat 64 (64 * l)
  r14 : reg m .r14 = BitVec.ofNat 64 l

end

end

public section

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem wordsAt_all [Kraken.Labels] {c : Call} {rs : List (BitVec 64 × Nat)} {env : Env} {d : DataMem} : ∀ {ws : List Write}, (∀ w ∈ ws, w.n = 8 ∧ 8 ≤ w.off + 8 * w.r ∧ w.r ≤ rs.length ∧ WordAt d (adr c rs w.r w.off) 8 (w.v.eval env).toNat) → WordsAt c rs env d ws
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, wordsAt_all fun w hw ↦ h w (List.mem_cons_of_mem _ hw)⟩

/-- The words `wds` of the frame. -/
theorem wordsAt_wds [Kraken.Labels] {c : Call} {rs : List (BitVec 64 × Nat)} {env : Env} {m : MachineData} {o o' n : Nat} {f : Nat → Sym} (e : o' = o + 8) (h : ∀ j < n, FW c m (o + 8 * j) ((f j).eval env).toNat) :
    ∀ w ∈ wds 0 o' n f, w.n = 8 ∧ 8 ≤ w.off + 8 * w.r ∧ w.r ≤ rs.length ∧ WordAt m.dmem (adr c rs w.r w.off) 8 (w.v.eval env).toNat := fun w hw ↦ by
  subst e
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  refine ⟨rfl, by simp only; omega, Nat.zero_le _, ?_⟩
  have := h j (List.mem_range.mp hj)
  rwa [show o + 8 * j = o + 8 + 8 * j - 8 by omega] at this

theorem pG_app {m0 : MachineData} {as bs : List (BitVec 64)} {i j : Nat} (hi : i = 18 + as.length) : pG m0 (as ++ bs) (i + j) = bs.getD j 0 := by
  have := pG_at (m0 := m0) (vs := as ++ bs) (i := as.length + j) (v := bs.getD j 0) (by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left])
  rwa [← Nat.add_assoc, ← hi] at this

theorem getD_range {α : Type} {f : Nat → α} {d : α} {n j : Nat} (h : j < n) : ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {x y : Nat}

theorem minus_eval (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (h : y ≤ x) : (minus a b).eval env = BitVec.ofNat 64 (x - y) := by
  simp only [minus, Sym.eval, ha, hb, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_eq]
  exact ofNat_sub h

theorem plus_eval : (plus a b).eval env = a.eval env + b.eval env := by
  simp only [plus, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]

theorem at40_eval {p : BitVec 64} (ha : a.eval env = p) (hb : b.eval env = BitVec.ofNat 64 x) : (at40 a b).eval env = off p (40 * x) := by
  simp only [at40, plus, Sym.eval, ha, hb, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, off]
  congr 2
  omega

theorem lit_eval {n : Nat} : (Sym.lit n).eval env = BitVec.ofNat 64 n := by simp only [Sym.eval]

end

/-- A vector of two zero lanes or of one. -/
theorem zero_lanes [Kraken.Labels] {env : Env} {x : BitVec 512} {n : Nat} (h : VecOk env ((List.replicate n 0).map Sym.lit) x) : Lan4 x ∧ lsum x = 0 := by
  have h := lits_ok.mpr h
  have z : ∀ j, 64 * j < 512 → lane64 x j = 0 := fun j hj ↦ by
    rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  exact ⟨fun j _ hj ↦ z j hj, by unfold lsum; rw [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide)]; decide⟩

/-- A multiple of `q` taken off. -/
theorem ofNat_neg {q x : Nat} (h : q ≤ x) (hq : q ≤ 2 ^ 64) : BitVec.ofNat 64 (2 ^ 64 - q) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - q) := by
  rw [← BitVec.ofNat_add, show 2 ^ 64 - q + x = 2 ^ 64 + (x - q) by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}

/-- The blocks that each cut of the loops over the sides holds. -/
@[expose] def bltOwn (c : Call) (F : Fix) (cols : BitVec 64) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat) (n : Nat) (X : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ (lbBlocks buf T n ++ X))

omit [Host] in
theorem own_nil {n : Nat} : ∀ b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ lbBlocks buf T n)), b ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T n [] := fun b hb ↦ by
  rw [bltOwn, List.append_nil]; exact hb

/-- **A walk of the loops over the sides** that writes none of the words that `Blt` has. -/
theorem Blt.walked (C : BltLib k Sr c s0) {N : Nat → Nat} {bs : List ProverAsm.Model.Bus.Leaves.LeafBlock} (h : Blt c F s sp lines cols N bs buf T [] m) {L : List (Nat × Nat)} (hb : Body c σ' lines (bltOwn c F cols buf T bs.length []) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: bltOwn c F cols buf T bs.length []) m m') (hc : (bltClear L && clear L 1112 24) = true) : Blt c F s sp lines cols N bs buf T [] m' :=
  h.keep C.entry hb ⟨hs.fr, hs.own.sub own_nil⟩ hc

end

end

end ProverAsm.Bus.X64.Balance.CutState
