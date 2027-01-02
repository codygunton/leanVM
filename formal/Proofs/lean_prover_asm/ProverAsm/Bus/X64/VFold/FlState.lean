module

public import ProverAsm.Bus.X64.VFold.FkState
public import ProverAsm.Bus.X64.VFold.Msg
public import ProverAsm.Bus.X64.Products.VMessage.Load.Test
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts

/-!
# `vertical::fold`'s task: the message's block: what its walks start from

The definitions and facts of `Fl` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (bshr beq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- The shift as the code computes it from the `SplitEq`'s header (region 10): `(61 + loBits) & 63`
in 32 bits. -/
def shSym : Sym := .bin .and .W32 (.bin .add .W32 (.lit 61) (.load 10 72 4)) (.lit 63)

/-- The edge from `fk` to `mq`: the shift (ghost 48). -/
def σMq : List (Nat × Sym) := [(48, shSym)]

/-- The edge from `fk` to `flush`'s return: the shift (ghost 48), the new block (49). -/
def σFl : List (Nat × Sym) := [(48, shSym), (49, .bin .shr .W64 (.var 31) shSym)]

/-- `flush`'s results: the message's words at 3232, ghosts 100 to 159. -/
def resFl : List (Nat × Nat × Nat) := (List.range 60).map fun q => (8, 3232 + 8 * q, 100 + q)

/-- The cut's word of the message's word `q` at 3232: its sums and totals, its block, its `SplitEq`. -/
def msgV (q : Nat) : Sym := if q < 60 then .var (100 + q) else if q = 60 then .var 33 else .ptr 10 0

/-- The task's facts but the message: they read ghost 31 and memory off the task's stack only. -/
def YKeep (S : Nat) (m0 : MachineData) (Y : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', Y g d → g' 31 = g 31 → (∀ a, ¬Stk m0 S a → d'.dmem.get? a = d.dmem.get? a) → Y g' d'

/-- After `flush` (`fl`): `Pfk`, the shift (ghost 48), the flushed message with the old block at
3712 (ghost 33), the new block (ghost 49). -/
structure Pfl [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pfk S inputs r dst i m0 g d where
  sh : (g 48).toNat = eq.loBits - 3
  msg : MsgQ { vpreM inputs r eq i (g 31).toNat with block := (vmsgAt inputs r eq i (g 31).toNat).block } g
  nb : (g 49).toNat = (vpreM inputs r eq i (g 31).toNat).block

/-- The message's block current (`mq`): `Pfk`, the shift (ghost 48), the message `vpreM`. -/
structure Pmq [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq)
    (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pfk S inputs r dst i m0 g d where
  sh : (g 48).toNat = eq.loBits - 3
  msg : MsgQ (vpreM inputs r eq i (g 31).toNat) g

end

public section

theorem msgV_mem : ∀ q < 62, (⟨8, 3232 + 8 * q, 8, msgV q⟩ : Write) ∈ fk.words := by
  decide

theorem σFl_none {j : Nat} (h1 : j ≠ 48) (h2 : j ≠ 49) : σFl.lookup j = none :=
  Products.VMessage.lookup_none_of_ne fun q hq e => by
    simp only [σFl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at e <;> omega

theorem σMq_none {j : Nat} (h : j ≠ 48) : σMq.lookup j = none :=
  Products.VMessage.lookup_none_of_ne fun q hq e => by
    simp only [σMq, List.mem_singleton] at hq
    subst hq; simp at e; omega

theorem resFl_find : ∀ q < 60, resFl.find? (fun x => x.2.2 == 100 + q) = some (8, 3232 + 8 * q, 100 + q) := by
  decide

theorem resFl_none {j : Nat} (h : j < 100 ∨ 160 ≤ j) : resFl.find? (fun x => x.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resFl, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

/-- The accumulators' ghosts: word `w` of coefficient `c` of accumulator `k` at `100 + 12 k + 4 c + w`. -/
theorem accGhostV : ∀ k < 4, ∀ c < 3, ∀ w < 4,
    ghostOf Add.accFacts (.acc k c w) = some (100 + 12 * k + 4 * c + w) := by
  decide

/-- **A `MsgQ` as `msg_words` reads it**: the ghosts renumbered as `vertical::message`'s block's test
has them (sums and totals from 300, the block 24, the `SplitEq`'s address 23). -/
@[expose] def msgGh (g : Nat → BitVec 64) : Nat → BitVec 64 := fun j => if j = 24 then g 33 else if j = 23 then g 25 else g (j - 200)

theorem msgGh_acc {m : Vertical.Message} {g : Nat → BitVec 64} (h : MsgQ m g) :
    AccInv Products.VMessage.accFacts (msgGh g) (Products.VMessage.msgN m.sums) := by
  intro k hk c hc
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := h.sums k hk c hc
  rw [accGhostV k hk c hc 0 (by decide), Option.some.injEq] at e0
  rw [accGhostV k hk c hc 1 (by decide), Option.some.injEq] at e1
  rw [accGhostV k hk c hc 2 (by decide), Option.some.injEq] at e2
  rw [accGhostV k hk c hc 3 (by decide), Option.some.injEq] at e3
  subst e0 e1 e2 e3
  refine ⟨_, _, _, _, Products.VMessage.accGhost k hk c hc 0 (by decide),
    Products.VMessage.accGhost k hk c hc 1 (by decide), Products.VMessage.accGhost k hk c hc 2 (by decide),
    Products.VMessage.accGhost k hk c hc 3 (by decide), ?_⟩
  have e : ∀ w < 4, msgGh g (300 + 12 * k + 4 * c + w) = g (100 + 12 * k + 4 * c + w) := fun w hw => by
    simp only [msgGh, show 300 + 12 * k + 4 * c + w ≠ 24 by omega, show 300 + 12 * k + 4 * c + w ≠ 23 by omega,
      ite_false, show 300 + 12 * k + 4 * c + w - 200 = 100 + 12 * k + 4 * c + w by omega]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  exact hv

/-- **The blocks the message's groups fall in**: each one of the tree's groups below `N`, shifted. -/
theorem foldl_block {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {t : Fin 3} {N : Nat} :
    ∀ (l : List Nat) (m : Vertical.Message), (∃ x < N, m.block = x / 2 ^ (eq.loBits - 3)) → (∀ x ∈ l, x < N) →
      ∃ x < N, (l.foldl (vstep inputs r eq t) m).block = x / 2 ^ (eq.loBits - 3)
  | [], _, h, _ => h
  | x :: l, m, h, hl => by
    refine foldl_block l _ ?_ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    unfold vstep
    split
    · exact h
    · by_cases hc : x / 2 ^ (eq.loBits - 3) ≠ m.block
      · exact ⟨x, hl x List.mem_cons_self, by simp [Vertical.Message.add, hc]⟩
      · simp only [Vertical.Message.add, hc, ite_false]
        exact h

/-- A fact `YKeep` keeps, `XKeep` keeps. -/
theorem YKeep.x {S : Nat} {m0 : MachineData} {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) :
    XKeep S m0 Y :=
  fun g g' d d' hy h31 _ _ hm => hY g g' d d' hy h31 hm

/-- **The carried facts**: the message `vmsgAt g` and `Y` kept as `XKeep` asks. -/
theorem xkeep_msg {S : Nat} {m0 : MachineData} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i : Nat}
    {Y : (Nat → BitVec 64) → MachineData → Prop} (hY : YKeep S m0 Y) :
    XKeep S m0 (fun g d => MsgQ (vmsgAt inputs r eq i (g 31).toNat) g ∧ Y g d) :=
  fun g g' d d' ⟨hq, hy⟩ h31 h33 hm hmem => ⟨by rw [h31]; exact hq.keep h33 hm, hY g g' d d' hy h31 hmem⟩

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The message's block is below `hi`'s size**, at a cut with `Ph`. -/
theorem vmsgAt_block_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) {g : Nat → BitVec 64} {d : MachineData}
    (hP : Ph S inputs dst i m0 g d) : (vmsgAt inputs r eq i (g 31).toNat).block < eq.hi.size := by
  obtain ⟨-, -, hfit⟩ := eq_fits hpre
  have hN : (g 31).toNat < vNOut inputs (task inputs i).1 := by
    have := hP.lt
    have : (g 32).toNat ≤ vNOut inputs (task inputs i).1 := by rw [hP.en]; exact Nat.min_le_left _ _
    omega
  have hfirst := (task_first hpre).2
  have h0 : ∃ x < vNOut inputs (task inputs i).1,
      (Vertical.Message.new eq (task inputs i).2).block = x / 2 ^ (eq.loBits - 3) := ⟨_, hfirst, rfl⟩
  obtain ⟨x, hx, e⟩ : ∃ x < vNOut inputs (task inputs i).1,
      (vmsgAt inputs r eq i (g 31).toNat).block = x / 2 ^ (eq.loBits - 3) := by
    unfold vmsgAt
    split
    · exact foldl_block _ _ h0 fun y hy => by
        have := List.mem_range'_1.mp hy
        omega
    · exact h0
  rw [e]
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hfit

/-- **The shift** at a cut with the `SplitEq`'s header as region 10. -/
theorem shSym_eval (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) (hb : env.base 10 = envW m0 1) :
    shSym.eval env = BitVec.ofNat 64 (eq.loBits - 3) := by
  obtain ⟨⟨⟨-, -, h72⟩, hw80, -⟩, -⟩ := eq8 hpre
  obtain ⟨h3, h67, -⟩ := eq_fits hpre
  have L : env.load 10 72 4 = BitVec.ofNat 64 eq.loBits :=
    loadW_now hpre hS hM h0 hb h72 (fun j hj => by
      have := hw80 (72 + j) (by omega); simpa only [off, addr_add] using this) (by decide)
      (Nat.lt_of_lt_of_le h67 (by decide))
  show BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 61) (env.load 10 72 4)) (BitVec.ofNat 64 63) = _
  rw [L, Products.VMessage.sh_val _ h67 h3]

/-- **The `SplitEq` for `flush`**, in any memory that agrees with the entry's on the inputs: at the
environment's word 1, its `hi` buffer among the inputs. -/
theorem splitEq_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) {d : DataMem}
    (hk : ∀ a, inp a → d.get? a = m0.dmem.get? a) :
    SplitEqAt d (envW m0 1) eq ∧ ∀ q p, VecEAt d (off (envW m0 1) 24) q eq.hi.toList →
      InRange q (24 * eq.hi.size) p → inp p := by
  obtain ⟨⟨⟨-, -, h72⟩, hw80, lp, hp, hlo, hhi, hwl, hwh⟩, -⟩ := eq8 hpre
  have w24 : Within inp (off (envW m0 1) 24) 24 := fun j hj => by
    have := hw80 (24 + j) (by omega); simpa only [off, addr_add] using this
  have hhi' := Products.VMessage.vecE_keep hk hhi w24 (by simpa using hwh)
  refine ⟨⟨⟨lp, Products.VMessage.vecE_keep hk hlo (fun j hj => hw80 j (by omega)) (by simpa using hwl)⟩,
    ⟨hp, hhi'⟩, ProverAsm.Bus.X64.UsizeAt.of_eq h72 fun j hj => hk _ (by
      have := hw80 (72 + j) (by omega); simpa only [off, addr_add] using this)⟩, fun q p hq hin => ?_⟩
  have eq' : q = hp := by
    obtain ⟨-, -, hq8, -⟩ := hq.1
    obtain ⟨-, -, hh8, -⟩ := hhi'.1
    have a := ProverAsm.Bus.X64.word_of_usizeAt hq8
    rw [ProverAsm.Bus.X64.word_of_usizeAt hh8] at a
    rw [ofNat_toNat64 q, ofNat_toNat64 hp, a]
  subst eq'
  have hnw := hq.2.1
  simp only [Array.length_toList] at hnw
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hin
  obtain ⟨j, hj, rfl⟩ := addr_of_range hin.1 hin.2
  exact hwh j (by simpa using hj)

/-- **The `SplitEq`'s 80 bytes for `flush`**: not wrapping, apart from a `Message` on the task's
stack at `a`. -/
theorem splitEq_apart (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (ha1 : (rspOf m0).toNat - S ≤ a.toNat) (ha2 : a.toNat + 480 ≤ (rspOf m0).toNat) :
    NoWrap (envW m0 1) 80 ∧ ∀ p, InRange (envW m0 1) 80 p → ¬ InRange a 480 p := by
  obtain ⟨⟨-, hw80, -⟩, hnw, -⟩ := eq8 hpre
  have hsf := stack_facts hpre
  refine ⟨hnw, fun p hp hpa => ?_⟩
  unfold NoWrap at hnw
  rw [inRange_iff (by omega)] at hp
  obtain ⟨j, hj, rfl⟩ := addr_of_range hp.1 hp.2
  have hj' : (envW m0 1 + BitVec.ofNat 64 j).toNat = (envW m0 1).toNat + j := toNat_add_ofNat _ _ (by omega)
  have hin := hw80 j hj
  simp only [off] at hin
  apply (inp_off hpre hS hin).1
  rw [scratchRet_iff hpre]
  rw [inRange_iff (by omega)] at hpa
  omega

omit [Host] in
/-- The regions the task writes: the result's 288 bytes and the groups' 1536 each. -/
theorem outs_pos : ∀ q ∈ outs inputs dst i m0, 0 < q.2 := by
  intro q hq
  simp only [outs, List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | ⟨j, -, rfl⟩
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _

end

end

end ProverAsm.Bus.X64.VFold
