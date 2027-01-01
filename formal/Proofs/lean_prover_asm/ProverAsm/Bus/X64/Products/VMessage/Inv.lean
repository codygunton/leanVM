module

public import ProverAsm.Bus.X64.Products.VMessage.Base
public import ProverAsm.Bus.X64.Products.VMessage.Block.All
public import ProverAsm.Bus.X64.Products.Closure.KitLanes

/-!
# `vertical::message`'s task: the loop's invariant

The model's message after the task's groups from `task · TASK` below `n` (`msgAt`); `messageTask`
is it at the task's last group (`lastG`), finished. The loop's cuts carry `Bs` and `LoopQ`: the
environment's words at their ghosts, group `j` in R12 and its rows' address in R13, the message's
block (ghost 24) and totals (`348 + i`) those of `msgAt n`, and `PH`'s accumulators its sums.

The identity's runs as the code reads them (`ones_facts`, `run_obj`, `run_load`).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

set_option Elab.async false

@[expose] public section

/-- The environment's word `j` at the entry. -/
def envW (m0 : MachineData) (j : Nat) : BitVec 64 := word m0.dmem (off (reg m0 .rsi) (8 * j))

/-- The task's last group (exclusive). -/
def lastG (values : Array E) (task : Nat) : Nat :=
  min (task * Vertical.TASK + Vertical.TASK) ((values.size + 63) / 64)

/-- A group's step of the task: skipped where the runs cover it, else added. -/
def stepM (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (m : Vertical.Message) (g : Nat) :
    Vertical.Message :=
  if Vertical.covered ones (16 * g) (16 * g + 16) then m else m.add eq g (Vertical.load values g)

/-- The message after the task's groups below `n`. -/
def msgAt (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task n : Nat) : Vertical.Message :=
  (List.range' (task * Vertical.TASK) (n - task * Vertical.TASK)).foldl (stepM values ones eq)
    (Vertical.Message.new eq (task * Vertical.TASK))

/-- The loop's facts but `Bs`: the environment's words at their ghosts, group `j` (R12) and its
rows' address (R13), the message `m`'s block and totals. -/
structure LoopQ (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat) (m0 : MachineData)
    (j : Nat) (m : Vertical.Message) (g : Nat → BitVec 64) : Prop where
  e23 : g 23 = envW m0 1
  e25 : (g 25).toNat = lastG values task
  e26 : (g 26).toNat = values.size
  e27 : g 27 = envW m0 4
  e28 : (g 28).toNat = ones.length
  e31 : g 31 = envW m0 2
  grp : (g 29).toNat = j
  r13 : g 30 = envW m0 4 + BitVec.ofNat 64 (1536 * j + 1360)
  lo : task * Vertical.TASK ≤ j
  hi : j < lastG values task
  blk : (g 24).toNat = m.block
  tot : ∀ i (h : i < 12), g (348 + i) = lwk (i % 3) (m.total ⟨i / 3, by omega⟩)

/-- At a loop's cut: `Bs`, `LoopQ`, `PH`'s accumulators the sums of `msgAt n`. -/
def LP [Kraken.Labels] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (j n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PH (fun g d => Bs S m0 g d ∧ LoopQ values ones eq task m0 j (msgAt values ones eq task n) g)
    (msgN (msgAt values ones eq task n).sums)

end

public section

section
variable {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat}

theorem msgAt_succ {n : Nat} (h : task * Vertical.TASK ≤ n) :
    msgAt values ones eq task (n + 1) = stepM values ones eq (msgAt values ones eq task n) n := by
  unfold msgAt
  rw [show n + 1 - task * Vertical.TASK = (n - task * Vertical.TASK) + 1 by omega, List.range'_concat,
    List.foldl_append, Nat.one_mul, show task * Vertical.TASK + (n - task * Vertical.TASK) = n by omega]
  rfl

theorem messageTask_eq : Vertical.messageTask values ones eq task =
    (msgAt values ones eq task (lastG values task)).finish eq := by
  unfold Vertical.messageTask msgAt lastG stepM
  rfl

theorem msgAt_covered {n : Nat} (h : task * Vertical.TASK ≤ n)
    (hc : Vertical.covered ones (16 * n) (16 * n + 16) = true) :
    msgAt values ones eq task (n + 1) = msgAt values ones eq task n := by
  rw [msgAt_succ h, stepM]
  simp only [hc, ↓reduceIte]

end

/-- The accumulators' facts at the ghosts `300 + n`. -/
theorem accFacts_ghost {f : Fact At} {j : Nat} (h : ghostOf accFacts f = some j) : 300 ≤ j ∧ j < 348 := by
  have := ghostOf_mem h
  simp only [accFacts, List.mem_map, List.mem_range, Prod.mk.injEq] at this
  obtain ⟨n, hn, rfl, -⟩ := this
  omega

/-- `AccInv` over `accFacts` reads only the ghosts `300` to `347`. -/
theorem accInv_ext {g g' : Nat → BitVec 64} {S : Nat → E} (h : ∀ i < 48, g' (300 + i) = g (300 + i))
    (hI : AccInv accFacts g S) : AccInv accFacts g' S := by
  have e : ∀ {f : Fact At} {j}, ghostOf accFacts f = some j → g' j = g j := fun {f j} hj => by
    obtain ⟨h1, h2⟩ := accFacts_ghost hj
    have := h (j - 300) (by omega)
    rwa [show 300 + (j - 300) = j by omega] at this
  intro k hk c hc
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := hI k hk c hc
  exact ⟨j0, j1, j2, j3, e0, e1, e2, e3, by rw [e e0, e e1, e e2, e e3]; exact hv⟩

/-- `LoopQ` at ghosts that keep its own. -/
theorem LoopQ.keep {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat}
    {m0 : MachineData} {j : Nat} {m : Vertical.Message} {g g' : Nat → BitVec 64}
    (hQ : LoopQ values ones eq task m0 j m g)
    (hl : ∀ i < 32, g' i = g i) (hm : ∀ i < 12, g' (348 + i) = g (348 + i)) :
    LoopQ values ones eq task m0 j m g' :=
  ⟨by rw [hl 23 (by decide)]; exact hQ.e23, by rw [hl 25 (by decide)]; exact hQ.e25,
    by rw [hl 26 (by decide)]; exact hQ.e26, by rw [hl 27 (by decide)]; exact hQ.e27,
    by rw [hl 28 (by decide)]; exact hQ.e28, by rw [hl 31 (by decide)]; exact hQ.e31,
    by rw [hl 29 (by decide)]; exact hQ.grp, by rw [hl 30 (by decide)]; exact hQ.r13, hQ.lo, hQ.hi,
    by rw [hl 24 (by decide)]; exact hQ.blk, fun i hi => by rw [hm i hi]; exact hQ.tot i hi⟩

/-- `LP` at new ghosts and memory that keep its ghosts, `Bs` there. -/
theorem LP.keep [Kraken.Labels] {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
    {task : Nat} {m0 : MachineData} {j n : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hP : LP S values ones eq task m0 j n g d) (hB : Bs S m0 g' d') (hl : ∀ i < 32, g' i = g i)
    (hh : ∀ i < 60, g' (300 + i) = g (300 + i)) : LP S values ones eq task m0 j n g' d' := by
  obtain ⟨⟨-, hQ⟩, ⟨h22, h21, h19⟩, hI⟩ := hP
  refine ⟨⟨hB, hQ.keep hl fun i hi => ?_⟩, ⟨?_, ?_, ?_⟩, accInv_ext (fun i hi => hh i (by omega)) hI⟩
  · have := hh (48 + i) (by omega); rwa [show 300 + (48 + i) = 348 + i by omega] at this
  · rw [hl 22 (by decide), hl 21 (by decide)]; exact h22
  · rw [hl 21 (by decide)]; exact h21
  · rw [hl 19 (by decide)]; exact h19

/-! ## The environment -/

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- **The identity's runs** at the environment's word 2, their count at its word 3. -/
theorem ones_facts (hpre : VMessagePre rt S values ones eq task inp m0) :
    RangesAt m0.dmem (envW m0 2) ones ∧ Within inp (envW m0 2) (16 * ones.length) ∧
      UsizeAt m0.dmem (off (reg m0 .rsi) 24) ones.length := by
  obtain ⟨g, e, op, vp, -, -, hop, -, -, hl, -, -, -, -, hr, -, -, -, hw, -⟩ := env_m0 hpre
  have : envW m0 2 = op := ProverAsm.Bus.X64.FoldWindow.ptr_word hop
  rw [this]
  exact ⟨hr, hw, hl⟩

/-- An object within the bytes the task reads, not wrapping, is shorter than memory. -/
theorem size_lt (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {a : BitVec 64} {n : Nat}
    (hw : Within inp a n) (hnw : NoWrap a n) : n < 2 ^ 64 := by
  by_contra hc
  have hn : n = 2 ^ 64 := by unfold NoWrap at hnw; omega
  have ha : a.toNat = 0 := by unfold NoWrap at hnw; omega
  have := (TaskPre.inp_off hpre.1 hS (hw (rspOf m0 - a).toNat (by rw [hn]; exact (rspOf m0 - a).isLt))).1
  apply this
  rw [TaskPre.scratchRet_iff hpre.1]
  have e : off a (rspOf m0 - a).toNat = rspOf m0 := by
    show a + BitVec.ofNat 64 (rspOf m0 - a).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  have := (TaskPre.stack hpre.1)
  omega

/-- The runs' bytes are fewer than memory. -/
theorem ones_len (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) :
    16 * ones.length < 2 ^ 64 :=
  size_lt hpre hS (ones_facts hpre).2.1 (ones_facts hpre).1.1

omit [Host] in
theorem within_sub {a : BitVec 64} {n o len : Nat} (hw : Within inp a n) (h : o + len ≤ n) :
    Within inp (a + BitVec.ofNat 64 o) len := fun t ht => by
  have := hw (o + t) (by omega)
  show inp (a + BitVec.ofNat 64 o + BitVec.ofNat 64 t)
  rw [addr_add]
  exact this

/-- **Run `i`'s bytes `[o, o + n)`**: read-only data of the task's input. -/
theorem run_obj (hpre : VMessagePre rt S values ones eq task inp m0) {i : Nat} (hi : i < ones.length)
    {o n : Nat} (ho : o + n ≤ 16) (hn : 0 < n) :
    InK S inp (outs m0) labRs m0 .rd (envW m0 2 + BitVec.ofNat 64 (16 * i + o)) n ∧ 0 < n := by
  obtain ⟨hr, hw, -⟩ := ones_facts hpre
  have hnw := hr.1
  unfold NoWrap at hnw
  refine ⟨⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun t ht => ?_,
    fun t ht => .inl ?_⟩, hn⟩
  · obtain ⟨h1, h2⟩ := hr.2 i hi
    rw [addr_add]
    by_cases ht8 : o + t < 8
    · have := ProverAsm.Bus.X64.Products.UsizeAt.mapped h1 (o + t) ht8
      simp only [off] at this
      rw [addr_add, ← Nat.add_assoc] at this
      exact this
    · have := ProverAsm.Bus.X64.Products.UsizeAt.mapped h2 (o + t - 8) (by omega)
      simp only [off] at this
      rw [addr_add, show 16 * i + 8 + (o + t - 8) = 16 * i + o + t by omega] at this
      exact this
  · have := within_sub hw (o := 16 * i + o) (len := n) (by omega) t ht
    exact this

/-- Run `i`'s start and end are words. -/
theorem run_lt (hpre : VMessagePre rt S values ones eq task inp m0) {i : Nat} (hi : i < ones.length) :
    (ones.getD i (0, 0)).1 < 2 ^ 64 ∧ (ones.getD i (0, 0)).2 < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := (ones_facts hpre).1.2 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨h1.1, h2.1⟩

/-- **Run `i`'s start and end, loaded** while `Bs` holds. -/
theorem run_load (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem) {r i : Nat}
    (hi : i < ones.length) :
    (env.base r = envW m0 2 + BitVec.ofNat 64 (16 * i) →
      env.load r 0 8 = BitVec.ofNat 64 (ones.getD i (0, 0)).1) ∧
    (env.base r = envW m0 2 + BitVec.ofNat 64 (16 * i + 8) →
      env.load r 0 8 = BitVec.ofNat 64 (ones.getD i (0, 0)).2) := by
  obtain ⟨hr, hw, -⟩ := ones_facts hpre
  obtain ⟨h1, h2⟩ := hr.2 i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hz : BitVec.ofNat 64 0 = 0#64 := rfl
  refine ⟨fun hb => load_inp hpre hS hB h0 (by rw [hb, hz, BitVec.add_zero]) (within_sub hw (by omega)) h1,
    fun hb => load_inp hpre hS hB h0 (by rw [hb, hz, BitVec.add_zero]) (within_sub hw (by omega)) h2⟩

/-- **The rows**: at the environment's word 4, within the bytes the task reads. -/
theorem vals_facts (hpre : VMessagePre rt S values ones eq task inp m0) :
    EsAt m0.dmem (envW m0 4) values.toList ∧ Within inp (envW m0 4) (24 * values.size) := by
  obtain ⟨g, e, op, vp, -, -, -, -, -, -, hvp, -, -, -, -, hes, -, -, -, hw⟩ := env_m0 hpre
  have : envW m0 4 = vp := ProverAsm.Bus.X64.FoldWindow.ptr_word hvp
  rw [this]
  exact ⟨hes, hw⟩

/-- **The rows' bytes `[o, o + n)`**: read-only data of the task's input. -/
theorem vals_obj (hpre : VMessagePre rt S values ones eq task inp m0) {o n : Nat}
    (ho : o + n ≤ 24 * values.size) (hn : 0 < n) :
    InK S inp (outs m0) labRs m0 .rd (envW m0 4 + BitVec.ofNat 64 o) n ∧ 0 < n := by
  obtain ⟨hes, hw⟩ := vals_facts hpre
  have hnw := hes.1
  simp only [Array.length_toList] at hnw
  unfold NoWrap at hnw
  have hl : (values.toList.flatMap E.toBytes).length = 24 * values.size := by
    rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length,
      Array.length_toList]
  refine ⟨⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun t ht => ?_,
    fun t ht => .inl (within_sub hw (by omega) t ht)⟩, hn⟩
  rw [addr_add, ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
    List.getElem?_eq_getElem (by rw [hl]; omega)]
  rfl

/-- **A limb of a row, loaded** while `Bs` holds: limb `k` of row `e`. -/
theorem val_load (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem) {r o e k : Nat}
    (he : e < values.size) (hk : k < 3)
    (hb : env.base r + BitVec.ofNat 64 o = envW m0 4 + BitVec.ofNat 64 (24 * e + 8 * k)) :
    env.load r o 8 = ProverAsm.Bus.X64.ProductsInto.limbW values[e] ⟨k, hk⟩ := by
  obtain ⟨hes, hw⟩ := vals_facts hpre
  have hl : (values.toList.flatMap E.toBytes).length = 24 * values.size := by
    rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length,
      Array.length_toList]
  apply ProverAsm.Bus.X64.ProductsInto.Kernel.load_of_byteOf
  intro t ht
  rw [← addr_add, hb, addr_add, h0, hB.mem _ (inp_not_wr hpre hS (by
      have := within_sub hw (o := 24 * e + 8 * k + t) (len := 1) (by omega) 0 (by decide)
      simpa [off] using this)),
    ProverAsm.Bus.X64.ProductsInto.BytesAt.get? hes.2 (by rw [hl]; omega),
    show 24 * e + 8 * k + t = 24 * e + (8 * k + t) by omega,
    ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? values.toList (by simpa using he) hk ht]
  rfl

/-- **The `SplitEq`'s header**: at the environment's word 1, 80 bytes the task reads. -/
theorem eqh_obj (hpre : VMessagePre rt S values ones eq task inp m0) :
    InK S inp (outs m0) labRs m0 .rd (envW m0 1) 80 ∧ 0 < 80 := by
  obtain ⟨g, e, op, vp, -, he, -, -, -, -, -, -, -, hsp, -, -, -, -, -, -⟩ := env_m0 hpre
  have : envW m0 1 = e := ProverAsm.Bus.X64.FoldWindow.ptr_word he
  rw [this]
  obtain ⟨⟨⟨⟨p1, ⟨cap, h0, h8, h16, -⟩, -⟩, ⟨p2, ⟨cap2, h24, h32, h40, -⟩, -⟩, h72⟩, hw80, -⟩, hnw, p3,
    ⟨cap3, h48, h56, h64, -⟩, -⟩ := hsp
  have hz : off e 0 = e := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨inK_inp hnw (mapped_words (k := 10) fun w hw => ?_) hw80, by decide⟩
  match w, hw with
  | 0, _ => exact ⟨_, by rw [hz]; exact h0⟩
  | 1, _ => exact ⟨_, h8⟩
  | 2, _ => exact ⟨_, h16⟩
  | 3, _ => exact ⟨_, h24⟩
  | 4, _ => exact ⟨_, by have := h32; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
  | 5, _ => exact ⟨_, by have := h40; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
  | 6, _ => exact ⟨_, h48⟩
  | 7, _ => exact ⟨_, by have := h56; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
  | 8, _ => exact ⟨_, by have := h64; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this⟩
  | 9, _ => exact ⟨_, h72.1, h72.2⟩

end

end

end ProverAsm.Bus.X64.Products.VMessage
