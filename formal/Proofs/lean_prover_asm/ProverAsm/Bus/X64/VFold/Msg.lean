module

public import ProverAsm.Bus.X64.VFold.Ft
public import ProverAsm.Bus.X64.VFold.Add.Cuts
public import ProverAsm.Bus.X64.Products.VMessage.Block.All

/-!
# `vertical::fold`'s task: its message

The task's message after its tree's groups below `n` (`vmsgAt`): from `Message.new` at the task's
first group, each group the identity's runs do not cover added (`Message.add`), as the model's
`taskMsg`. `MsgQ`: the message in the local area, its block at 3712 (ghost 33), its sums'
accumulators at 3232 (ghosts 100 to 147, `Add.accFacts`), its total at 3616 (ghosts 148 to 159,
lane `j / 3`'s limb `j % 3` at word `j`).
-/

namespace ProverAsm.Bus.X64.VFold

open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.VMessage (msgN)

@[expose] public section

/-- A group's step of task `t`'s message: skipped where the runs cover it, else added. -/
def vstep (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (t : Fin 3) (m : Vertical.Message)
    (g : Nat) : Vertical.Message :=
  if Vertical.covered (coarsen (inputs t).ones 1) (16 * g) (16 * g + 16) then m
  else m.add eq g (Vertical.foldGroup inputs (Vertical.splat r) t g)

/-- Task `i`'s message after its tree's groups below `n`. -/
def vmsgAt (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (i n : Nat) : Vertical.Message :=
  if h : (task inputs i).1 < 3 then
    (List.range' (task inputs i).2 (n - (task inputs i).2)).foldl (vstep inputs r eq ⟨_, h⟩)
      (Vertical.Message.new eq (task inputs i).2)
  else Vertical.Message.new eq (task inputs i).2

/-- The message group `j` is added to: `vmsgAt j`, flushed into its new block if the group's block
is another (`Message::add`'s first step). -/
def vpreM (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (i j : Nat) : Vertical.Message :=
  let m := vmsgAt inputs r eq i j
  if j / 2 ^ (eq.loBits - 3) ≠ m.block then { Vertical.Message.flush eq m with block := j / 2 ^ (eq.loBits - 3) }
  else m

/-- The message `m` in the local area: its block (ghost 33), its sums' accumulators (ghosts 100
to 147), its total (ghosts 148 to 159). -/
structure MsgQ (m : Vertical.Message) (g : Nat → BitVec 64) : Prop where
  blk : (g 33).toNat = m.block
  sums : AccInv Add.accFacts g (msgN m.sums)
  tot : ∀ j (h : j < 12), g (148 + j) = lwk (j % 3) (m.total ⟨j / 3, by omega⟩)

end

public section

/-- `MsgQ` reads the ghosts 33 and 100 to 159 only: a message of the same sums and total, its block
ghost 33's. -/
theorem MsgQ.keepB {m m' : Vertical.Message} {g g' : Nat → BitVec 64} (h : MsgQ m g)
    (hb : (g' 33).toNat = m'.block) (hs : m'.sums = m.sums) (ht : m'.total = m.total)
    (hm : ∀ j < 60, g' (100 + j) = g (100 + j)) : MsgQ m' g' := by
  refine ⟨hb, fun k hk c hc => ?_, fun j hj => by
    rw [show 148 + j = 100 + (48 + j) by omega, hm (48 + j) (by omega), ← show 148 + j = 100 + (48 + j) by omega, ht]
    exact h.tot j hj⟩
  rw [hs]
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := h.sums k hk c hc
  have hr : ∀ {q j}, ghostOf Add.accFacts (.acc k c q) = some j → g' j = g j := fun {q j} hj => by
    have := ghostOf_mem hj
    simp only [Add.accFacts, List.mem_map, List.mem_range, Prod.mk.injEq] at this
    obtain ⟨n, hn, rfl, -⟩ := this
    exact hm n (by omega)
  exact ⟨j0, j1, j2, j3, e0, e1, e2, e3, by rw [hr e0, hr e1, hr e2, hr e3]; exact hv⟩

/-- `MsgQ` reads the ghosts 33 and 100 to 159 only. -/
theorem MsgQ.keep {m : Vertical.Message} {g g' : Nat → BitVec 64} (h : MsgQ m g) (h33 : g' 33 = g 33)
    (hm : ∀ j < 60, g' (100 + j) = g (100 + j)) : MsgQ m g' :=
  h.keepB (by rw [h33]; exact h.blk) rfl rfl hm

/-- **A group's step of the message**, from the task's first group on. -/
theorem vmsgAt_succ {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i n : Nat}
    (ht : (task inputs i).1 < 3) (hn : (task inputs i).2 ≤ n) :
    vmsgAt inputs r eq i (n + 1) = vstep inputs r eq ⟨_, ht⟩ (vmsgAt inputs r eq i n) n := by
  simp only [vmsgAt, ht, ↓reduceDIte]
  rw [show n + 1 - (task inputs i).2 = n - (task inputs i).2 + 1 by omega, List.range'_concat,
    List.foldl_append, List.foldl_cons, List.foldl_nil, show (task inputs i).2 + 1 * (n - (task inputs i).2) = n by
      omega]

/-- **A covered group leaves the message.** -/
theorem vmsgAt_cov {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i n : Nat}
    (ht : (task inputs i).1 < 3) (hn : (task inputs i).2 ≤ n)
    (hc : Vertical.covered (coarsen (inputs ⟨_, ht⟩).ones 1) (16 * n) (16 * n + 16) = true) :
    vmsgAt inputs r eq i (n + 1) = vmsgAt inputs r eq i n := by
  rw [vmsgAt_succ ht hn, vstep]; simp only [hc, ↓reduceIte]

/-- **A group not covered is added**: the message `vpreM`, its sums `addTwo` of the folded group
under the `eq` factors of `n mod 2 ^ shift`. -/
theorem vmsgAt_add {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {i n : Nat}
    (ht : (task inputs i).1 < 3) (hn : (task inputs i).2 ≤ n)
    (hc : Vertical.covered (coarsen (inputs ⟨_, ht⟩).ones 1) (16 * n) (16 * n + 16) = false) :
    vmsgAt inputs r eq i (n + 1) = { vpreM inputs r eq i n with
      sums := ProverAsm.Bus.X64.Products.VMessage.addTwo
        (Vertical.foldGroup inputs (Vertical.splat r) ⟨_, ht⟩ n) (eq.lo8 (n % 2 ^ (eq.loBits - 3)))
        (vpreM inputs r eq i n).sums } := by
  rw [vmsgAt_succ ht hn, vstep]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The new message**: its block `first >> shift`, its words zero. -/
theorem msgQ_new {eq : SplitEq} {first : Nat} {g : Nat → BitVec 64}
    (h33 : (g 33).toNat = first / 2 ^ (eq.loBits - 3)) (h0 : ∀ j < 60, g (100 + j) = 0#64) :
    MsgQ (Vertical.Message.new eq first) g := by
  refine ⟨h33, fun k hk c hc => ?_, fun j hj => by
    rw [show 148 + j = 100 + (48 + j) by omega, h0 (48 + j) (by omega)]; exact (lwk_zero _).symm⟩
  have hz : ∀ {q j}, ghostOf Add.accFacts (.acc k c q) = some j → g j = 0#64 := fun {q j} hj => by
    have := ghostOf_mem hj
    simp only [Add.accFacts, List.mem_map, List.mem_range, Prod.mk.injEq] at this
    obtain ⟨n, hn, rfl, -⟩ := this
    exact h0 n (by omega)
  have g4 : ∀ q < 4, ∃ j, ghostOf Add.accFacts (.acc k c q) = some j := fun q hq =>
    Option.isSome_iff_exists.mp (accHas_sound (show accHas Add.accFacts = true by decide) k hk c hc q hq)
  obtain ⟨j0, e0⟩ := g4 0 (by decide)
  obtain ⟨j1, e1⟩ := g4 1 (by decide)
  obtain ⟨j2, e2⟩ := g4 2 (by decide)
  obtain ⟨j3, e3⟩ := g4 3 (by decide)
  refine ⟨j0, j1, j2, j3, e0, e1, e2, e3, ?_⟩
  rw [hz e0, hz e1, hz e2, hz e3, BitVec.xor_zero, red_zero]
  show 0#64 = lwk c (msgN 0 k)
  simp only [ProverAsm.Bus.X64.Products.VMessage.msgN, hk, dite_true]
  exact (lwk_zero c).symm

end

end ProverAsm.Bus.X64.VFold
