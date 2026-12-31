module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockTurn
public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.Bytes

/-!
# `run_layers` on a part of the layers: the closure's call

The closure calls `run_layers` with `log_d = layer + g` and the table of `standard(D)` (`gathered.rs`,
`transform_and_drain`). The trusted `RunLayersPre` takes one number `N` for both: R9 is `N`, and `NttAt` holds of the
table with the dimension `N`. The table's header has its dimension, so `NttAt` holds for one dimension only
(`nttAt_dim`). So `RunLayersSpec` says nothing of the closure's call unless `D = layer + g` (`runLayersPre_dim`). The
table is no prefix either: the evaluations' row `i` has `D - i` words, and `twiddle(layer, _)` reads the row
`D - layer - 1`.

`RunLayersWide N` is the contract that the call needs, with a table of a dimension `D` of its own: `D` at least the last
layer, with no list of live rows, within the bytes that the caller gives, and with `memcpy`'s GOT slot. It is an open
input. `layers_call` proves `LayersCall` from it.

`LayersGot`: the clauses of `RunLayersPre` on `memcpy`'s GOT slot (`GotAt`, apart from the buffer and the source) and on
the stack arguments. `RunLayersWidePre.layersGot`: a call's entry gives them, the source apart from the slot.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverX64V3Clmul.Runtime

set_option Elab.async false

@[expose] public section

theorem getD_at {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The words `xs`, `n` a row, as a buffer: 0 past a row's words. -/
def lanesOf (n : Nat) (xs : List K) : Buf := fun i j => if j < n then xs.getD (i * n + j) 0 else 0

/-- **Row `r` of lane `l` after `run_layers`** with the table of `standard(D)`: the layers from `first` up to `N`. -/
def layersWide (D : Nat) (a : RunLayersArgs) : Buf :=
  runLayersSub (AdditiveNtt.standard D) (lanesOf a.numNtts a.buf) (a.src.map fun s => lanesOf a.numNtts s.2) a.N a.first
    a.outer a.sub none

section
variable [Kraken.Labels]

/-- **`run_layers`' entry with a table of its own dimension `D`**, with `S` bytes of stack: `RunLayersPre` with `D` for
the table, no list of live rows, `memcpy`'s GOT slot, and the return address and the stack arguments in one piece, the
arguments apart from the buffer: the code reads them again in each sweep. -/
structure RunLayersWidePre (S D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  stack : StackOk m S
  tables : TablesAt m S runLayersTables
  tablesOff : ApartTables a.bufPtr (8 * a.buf.length) runLayersTables
  got : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8
  gotOff : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ scratchRet m S q ∧ ¬ InRange a.bufPtr (8 * a.buf.length) q
  ntt : NttAt m.dmem (reg m .rdi) ev tb D
  nttOff : ∀ r ∈ nttRegions (reg m .rdi) ev tb D, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 a.bufPtr (8 * a.buf.length)
  rsi : reg m .rsi = a.bufPtr
  rdx : (reg m .rdx).toNat = a.buf.length
  buf : KsAt m.dmem a.bufPtr a.buf
  bufOff : OffStack m S a.bufPtr (8 * a.buf.length)
  len : a.buf.length = 2 ^ (a.N - a.outer) * a.numNtts
  pos : 0 < a.numNtts
  src : match a.src with
    | none => reg m .rcx = 0
    | some (p, xs) => reg m .rcx = p ∧ p ≠ 0 ∧ (reg m .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧
        KsAt m.dmem p xs ∧ OffStack m S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length)
  r9 : (reg m .r9).toNat = a.N
  args : stackArg m 1 = a.numNtts ∧ stackArg m 2 = a.first ∧ stackArg m 3 = a.outer ∧ stackArg m 4 = a.sub ∧
    stackArg m 5 = 0
  live : a.live = none
  argsMap : Mapped m.dmem (off (rspOf m) 8) 48
  argsOff : NoWrap (rspOf m) 56 ∧ Apart (off (rspOf m) 8) 48 a.bufPtr (8 * a.buf.length)
  layers : a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ D ∧ D ≤ 63 ∧ a.sub < 2 ^ a.outer

/-- The bytes that the call may read: the table, the read-only tables, the source, the GOT slot, the buffer, the stack
with the arguments. -/
def LayersRd (S D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (m : MachineData) (q : BitVec 64) : Prop :=
  InRegions (nttRegions (reg m .rdi) ev tb D ++ tableRegions runLayersTables) q ∨
    (∃ s ∈ a.src, InRange s.1 (8 * s.2.length) q) ∨ InRange (gotAddr "memcpy") 8 q ∨
    InRange a.bufPtr (8 * a.buf.length) q ∨ scratchRet m S q ∨ InRange (off (rspOf m) 8) 48 q

/-- `run_layers`' return: the rows of the sub-block, and the bytes changed: the buffer and the stack. -/
structure RunLayersWidePost (S D : Nat) (a : RunLayersArgs) (m m' : MachineData) : Prop where
  rows : ∀ r < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
    BytesAt m'.dmem (off a.bufPtr (8 * (r * a.numNtts + l))) (layersWide D a r l).toBytes
  same : SameOutside m.dmem m'.dmem fun q => InRange a.bufPtr (8 * a.buf.length) q ∨ scratch m S q
  saved : Saved m m'
  df : m'.df = false

/-- **The clauses of `RunLayersPre` on `memcpy`'s GOT slot and the stack arguments**: the slot holds `memcpy`'s
address, apart from the stack, the buffer and the source; the return address and the arguments do not wrap around,
and the arguments are apart from the buffer. -/
def LayersGot (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop :=
  GotAt m S ((a.bufPtr, 8 * a.buf.length) :: (a.src.map fun s ↦ (s.1, 8 * s.2.length)).toList) ["memcpy"] ∧
    NoWrap (rspOf m) (8 + (runLayersArgs m).2) ∧
    Apart (runLayersArgs m).1 (runLayersArgs m).2 a.bufPtr (8 * a.buf.length)

end

/-- **`run_layers`' contract with a table of its own dimension**, with `N0` bytes of stack above the runtime's budget,
within any bytes `Rd` and `Wr` that hold what it reads and writes. -/
def RunLayersWide [Host] (N0 : Nat) : Prop :=
  ∀ (D : Nat) (ev tb : BitVec 64) (a : RunLayersArgs) (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (m : MachineData),
    RunLayersWidePre (rt.budget + N0) D ev tb a m → (∀ q, LayersRd (rt.budget + N0) D ev tb a m q → Rd q) →
    (∀ q, InRange a.bufPtr (8 * a.buf.length) q ∨ scratch m (rt.budget + N0) q → Wr q) →
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st => st.pc = retOf m ∧
      rspOf st.data = rspOf m + 8#64 ∧ RunLayersWidePost (rt.budget + N0) D a m st.data)
      ⟨m, Kraken.label! runLayersLabel⟩

end

public section

/-! ## The trusted contract's table -/

/-- **The table's header has its dimension**: `NttAt` holds for one dimension only. -/
theorem nttAt_dim {d : DataMem} {p ev tb ev' tb' : BitVec 64} {D N : Nat} (h : NttAt d p ev tb D)
    (h' : NttAt d p ev' tb' N) : D = N := by
  obtain ⟨-, ⟨_, -, -, h1, -⟩, -⟩ := h
  obtain ⟨-, ⟨_, -, -, h2, -⟩, -⟩ := h'
  have e := congrArg BitVec.toNat ((ProverAsm.Bus.X64.word_of_usizeAt h1).symm.trans
    (ProverAsm.Bus.X64.word_of_usizeAt h2))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at e

/-- **`RunLayersPre` holds of a call only if its last layer (R9) is the table's dimension.** -/
theorem runLayersPre_dim [Kraken.Labels] {rt : Runtime} {S D : Nat} {a : RunLayersArgs} {m : MachineData} {ev tb : BitVec 64}
    (h : RunLayersPre rt S a m) (hN : NttAt m.dmem (reg m .rdi) ev tb D) : D = a.N := by
  obtain ⟨-, -, -, -, -, -, ⟨_, _, h', -⟩, -⟩ := h
  exact nttAt_dim hN h'

/-! ## The values -/

/-- A layer reads its own lane only. -/
theorem layers_lane (tw : Nat → Nat → K) (N : Nat) {l : Nat} : ∀ (n first : Nat) (f f' : Buf),
    (∀ p, f p l = f' p l) → ∀ p, layers tw N first n f p l = layers tw N first n f' p l
  | 0, _, _, _, h, p => h p
  | n + 1, first, f, f', h, p => layers_lane tw N n (first + 1) _ _ (fun p => by simp only [layerPass, h]) p

/-- The word `j` of row `i` of a list of rows. -/
theorem lanes_ofFn {R n i j : Nat} (f : Nat → Nat → K) (hi : i < R) (hj : j < n) :
    lanesOf n (List.ofFn (n := R * n) fun i => f (i.val / n) (i.val % n)) i j = f i j := by
  have hlt : i * n + j < R * n := by
    have h1 : (i + 1) * n ≤ R * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  unfold lanesOf
  rw [ite_eq_left hj, ProverAsm.Commit.X64.Keep.getD_ofFn _ hlt]
  show f ((i * n + j) / n) ((i * n + j) % n) = f i j
  rw [Nat.add_comm (i * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hj]

/-- **A block's layers on the message's group are the pass's rows.** -/
theorem blockG_eq {y : GJob} (hok : y.gp.Ok) {bl x t : Nat} (hx : BlockIx y bl x t) {buf : Buf} {src : Buf}
    (hs : ∀ i < 2 ^ y.gp.g, ∀ j < 64, src i j = y.msgG x t i j) (h0 : ∀ i j, 64 ≤ j → src i j = 0) {i j : Nat}
    (hi : i < 2 ^ y.gp.g) (hj : j < 64) :
    runLayersSub (AdditiveNtt.standard y.gp.D) buf (some src) (y.gp.layer + y.gp.g) y.gp.layer y.gp.layer bl none i j =
      y.blockG bl x t i j := by
  have ht := hx.task
  have hl := hx.lane
  -- the rows of the message, 0 past the lanes
  let G : Buf := (y.src.model y.msg).buf y.gp.B y.gp.firstRow y.gp.numNtts fun _ _ => 0
  let G' : Buf := fun p l => if l < y.gp.numNtts then G p l else 0
  let r : Nat → Nat := fun j => if j < 64 then 8 * x + j / 8 else 0
  let σ : Nat → Nat := fun j => if j < 64 then 8 * t + j % 8 else y.gp.numNtts
  have hr : ∀ j, r j < y.gp.step := fun j => by
    show (if j < 64 then 8 * x + j / 8 else 0) < _
    split <;> omega
  have e := Gathered.runGroup_eq y.gp hok.layer_g buf (some src) bl r σ hr G' (fun i hi j => ?_) i hi j
  · refine Eq.trans e ?_
    have er : r j = 8 * x + j / 8 := ite_eq_left hj
    have es : σ j = 8 * t + j % 8 := ite_eq_left hj
    rw [er, es, layers_lane _ _ _ _ G' G (fun p => ite_eq_left (show 8 * t + j % 8 < y.gp.numNtts by omega)),
      Nat.add_assoc]
    rfl
  · show src i j = if σ j < y.gp.numNtts then G (bl * y.gp.B + r j + i * y.gp.step) (σ j) else 0
    by_cases h : j < 64
    · have er : r j = 8 * x + j / 8 := ite_eq_left h
      have es : σ j = 8 * t + j % 8 := ite_eq_left h
      rw [er, es, ite_eq_left (show 8 * t + j % 8 < y.gp.numNtts by omega), hs i hi j h, Nat.add_assoc]
      show laneWord y.msg y.nLanes y.gp.B y.gp.numNtts ((8 * x + j / 8 + i * y.gp.step) % y.gp.B) (8 * t + j % 8) =
        laneWord y.msg y.nLanes y.gp.B y.gp.numNtts ((bl * y.gp.B + (8 * x + j / 8 + i * y.gp.step)) % y.gp.B)
          (8 * t + j % 8)
      rw [Nat.mul_add_mod_self_right]
    · have es : σ j = y.gp.numNtts := ite_eq_right h
      rw [es, ite_eq_right (Nat.lt_irrefl _), h0 i j (by omega)]

/-! ## Groups and words -/

/-- A group's word. -/
theorem GroupAt.bytes {d : DataMem} {s : BitVec 64} {R : Nat} {G : Nat → Nat → K} (h : GroupAt d s R G) {r l : Nat}
    (hr : r < R) (hl : l < 64) : BytesAt d (off s (8 * (r * 64 + l))) (G r l).toBytes := fun i hi => by
  have hi8 : i < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hi
  have e := h (8 * r + l / 8) (by omega) (8 * (l % 8) + i) (by omega)
  unfold groupByte at e
  rw [show (8 * r + l / 8) / 8 = r by omega, show (8 * r + l / 8) % 8 = l / 8 by omega,
    show (8 * (l % 8) + i) / 8 = l % 8 by omega, show (8 * (l % 8) + i) % 8 = i by omega,
    show 8 * (l / 8) + l % 8 = l by omega, getD_at _ _ hi,
    show 64 * (8 * r + l / 8) + (8 * (l % 8) + i) = 8 * (r * 64 + l) + i by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc] at e
  exact e

/-- A group from its words. -/
theorem GroupAt.of_bytes {d : DataMem} {s : BitVec 64} {R : Nat} {G : Nat → Nat → K}
    (h : ∀ r < R, ∀ l < 64, BytesAt d (off s (8 * (r * 64 + l))) (G r l).toBytes) : GroupAt d s R G :=
    fun c hc j hj => by
  have hi : j % 8 < (G (c / 8) (8 * (c % 8) + j / 8)).toBytes.length := by
    rw [ProverAsm.Commit.X64.Keep.length_toBytes]
    omega
  have e := h (c / 8) (by omega) (8 * (c % 8) + j / 8) (by omega) (j % 8) hi
  unfold groupByte
  rw [getD_at _ _ hi]
  refine Eq.trans ?_ e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * (c / 8 * 64 + (8 * (c % 8) + j / 8)) + j % 8 = 64 * c + j by omega]

/-- Two regions are apart if no byte is in both. -/
theorem apart_of {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange hn hk fun _ hi hin => h _ hin (ProverAsm.Runtime.inRange_ofLt hi)

section
variable [Kraken.Labels] {S D : Nat} {ev tb : BitVec 64} {a : RunLayersArgs} {m : MachineData}

/-- **`LayersGot` from the slot's word**, off the stack and the buffer, the source apart from it, the arguments apart
from the buffer. The buffer and the source are not empty. -/
theorem layersGot_of
    (hg : WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧ NoWrap (gotAddr "memcpy") 8)
    (hgo : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ scratchRet m S q ∧ ¬ InRange a.bufPtr (8 * a.buf.length) q)
    (hb : 0 < a.buf.length) (hsl : ∀ s ∈ a.src, s.2.length = a.buf.length)
    (hgs : ∀ s ∈ a.src, ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ InRange s.1 (8 * s.2.length) q)
    (hargs : NoWrap (rspOf m) 56 ∧ Apart (off (rspOf m) 8) 48 a.bufPtr (8 * a.buf.length)) : LayersGot S a m := by
  refine ⟨⟨fun l hl => ?_, List.pairwise_singleton _ _⟩, hargs.1, hargs.2⟩
  obtain rfl := List.mem_singleton.mp hl
  refine ⟨bytesAt_of_word hg.1, hg.2, apart_of (by decide) (by omega) fun q hq hq' => (hgo q hq).1 hq',
    fun r hr => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact apart_of (by decide) (by omega) fun q hq hq' => (hgo q hq).2 hq'
  · cases hs : a.src with
    | none =>
      rw [hs] at hr
      exact absurd hr List.not_mem_nil
    | some s =>
      rw [hs, Option.map_some, Option.toList_some, List.mem_singleton] at hr
      subst hr
      have hl := hsl s hs
      exact apart_of (by decide) (by omega) fun q hq hq' => hgs s hs q hq hq'

/-- The source is as long as the buffer. -/
theorem RunLayersWidePre.srcLen (P : RunLayersWidePre S D ev tb a m) : ∀ s ∈ a.src, s.2.length = a.buf.length := by
  intro ⟨p, xs⟩ hs
  have h := P.src
  rw [show a.src = some (p, xs) from hs] at h
  exact h.2.2.2.1

/-- **A call's entry gives `LayersGot`**, the source apart from `memcpy`'s GOT slot. -/
theorem RunLayersWidePre.layersGot (P : RunLayersWidePre S D ev tb a m)
    (hgs : ∀ s ∈ a.src, ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ InRange s.1 (8 * s.2.length) q) :
    LayersGot S a m :=
  layersGot_of P.got P.gotOff (by rw [P.len]; exact Nat.mul_pos (Nat.two_pow_pos _) P.pos) P.srcLen hgs P.argsOff

end

/-- The table has evaluations. -/
theorem nttEvals_pos {D : Nat} (h : 0 < D) : 0 < (nttEvals D).length :=
  List.length_pos_of_mem (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h,
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩)

theorem runLayersTables_pos : ∀ t ∈ runLayersTables, 0 < t.2.length := by decide

/-! ## The call -/

namespace LoopCx

section
variable [Host] {X : LoopCx} {N S : Nat} {m : MachineData}

/-- The callee's stack is the claim's, below the frame. -/
theorem Turn.callee (T : X.Turn N) (H : X.In m.dmem) (hS : S + 560 ≤ X.D.S) (hsp : rspOf m = fr X.m0 0 - 48#64) :
    StackOk m S ∧ (∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q) ∧
      ∀ q, ProverAsm.Runtime.scratch m S q → InRange (rspOf X.m0 - BitVec.ofNat 64 X.D.S) (X.D.S - 504) q := by
  obtain ⟨h0, hN⟩ := T.deep H
  have eb : (rspOf m).toNat + 560 = (rspOf X.m0).toNat := by
    rw [hsp, dn_toNat h0 hN]
    exact Nat.sub_add_cancel (Nat.le_trans hN h0.1)
  have h1 := h0.1
  have h2 := h0.2.1
  have hb : S ≤ (rspOf m).toNat := by omega
  have n1 : S + 8 ≤ S + 560 + 8 := by omega
  have n2 : S + 504 ≤ S + 560 := by omega
  have h3 : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q := fun q hq =>
    callee_in h0 eb hS (below_toNat hb) n1 hq
  exact ⟨⟨hb, by omega, fun j hj => (H.loop.foot _ (.inr (.inl (h3 _
    (ProverAsm.Runtime.inRange_ofLt hj))))).1⟩, h3, fun q hq =>
      callee_low h0 eb hS (below_toNat hb) n2 hq⟩

/-- A region that every claim reads, as the callee has it: off its stack and off the worker's lines. -/
theorem Turn.region (T : X.Turn N) (H : X.In m.dmem) (h3 : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q)
    {p b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hw : NoWrap p n) (hR : ∀ q, InRange p n q → X.y.R q)
    (hb : ∀ q, InRange b k q → InWords (X.γ.tok X.c.worker) q) : OffStack m S p n ∧ Apart p n b k :=
  ⟨⟨hw, apart_of hn (by omega) fun q h1 h2 => (T.shared H (hR q h1)).2 (h3 q h2)⟩, apart_of hn hk fun q h1 h2 =>
    (T.site.use (c := X.c) (.inl (hR q h1))).2.2.1 (H.loop.rt q (hb q h2))⟩

/-- The table's regions. -/
theorem Turn.table (T : X.Turn N) (H : X.In m.dmem) (h3 : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q)
    {b : BitVec 64} {k : Nat} (hk : 0 < k) (hb : ∀ q, InRange b k q → InWords (X.γ.tok X.c.worker) q) :
    ∀ r ∈ nttRegions X.y.ntt X.y.ev X.y.tb X.y.gp.D, OffStack m S r.1 r.2 ∧ Apart r.1 r.2 b k := fun r hr => by
  have hD : 0 < X.y.gp.D := Nat.pos_of_ne_zero fun h => by
    have h8 := T.lane.step
    have e : X.y.gp.step = 1 := by
      unfold Gathered.step Gathered.logStep
      rw [h, Nat.zero_sub, Nat.zero_sub, Nat.pow_zero]
    omega
  obtain ⟨⟨-, he⟩, -, ht⟩ := H.loop.inv.2.1
  have hR : ∀ q, InRange r.1 r.2 q → X.y.R q := fun q hq =>
    .inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩
  simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact T.region H h3 (show 0 < nttBytes by decide) hk T.lane.ntt hR hb
  · exact T.region H h3 (Nat.mul_pos (by decide) (nttEvals_pos hD)) hk he.1 hR hb
  · refine T.region H h3 (Nat.mul_pos (by decide) hD) hk ?_ hR hb
    have hw := ht.1
    rw [ProverAsm.Commit.X64.RunLayers.length_nttTables] at hw
    unfold NoWrap at hw ⊢
    show X.y.tb.toNat + 6144 * X.y.gp.D ≤ 2 ^ 64
    omega

/-- The read-only tables. -/
theorem Turn.tabs (T : X.Turn N) (H : X.In m.dmem) (h3 : ∀ q, scratchRet m S q → scratchRet X.m0 X.D.S q)
    {b : BitVec 64} {k : Nat} (hk : 0 < k) (hb : ∀ q, InRange b k q → InWords (X.γ.tok X.c.worker) q) :
    TablesAt m S runLayersTables ∧ ApartTables b k runLayersTables := by
  have hsub : ∀ t ∈ runLayersTables, t ∈ transformTables := fun t ht => List.mem_append_left _ ht
  have hR : ∀ t ∈ runLayersTables, ∀ q, InRange (addrOf t.1) t.2.length q → X.y.R q := fun t ht q hq =>
    .inl ⟨(addrOf t.1, t.2.length), List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨t, hsub t ht, rfl⟩)), hq⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := T.lane.tabs t (hsub t ht)
    have g := T.region H h3 (runLayersTables_pos t ht) hk h1 (hR t ht) hb
    exact ⟨⟨H.loop.inv.2.2.1 t (hsub t ht), h2⟩, fun i hi => (T.shared H (hR t ht _
      (ProverAsm.Runtime.inRange_ofLt hi))).1, h1, g.1.2⟩
  · exact apart_of hk (runLayersTables_pos t ht) fun q h1 h2 =>
      (T.site.use (c := X.c) (.inl (hR t ht q h2))).2.2.1 (H.loop.rt q (hb q h1))

/-- **The closure's call of `run_layers`**, from the contract with a table of its own dimension. -/
theorem layers_call {k N0 : Nat} (hR : RunLayersWide N0) (hN : N0 + 560 ≤ N) : LayersCall k N := by
  intro X bl x t st T H hx h1 h2 hb hG hpc hret hsp hdf hdi hsi hdx hcx h8 h9 hargs
  have hroom := T.room
  obtain ⟨S, eS⟩ : ∃ S, S = X.D.rt.budget + N0 := ⟨_, rfl⟩
  have hS : S + 560 ≤ X.D.S := by omega
  obtain ⟨hst, h3, hlow⟩ := T.callee H hS hsp
  have hok := T.site.gpOk
  obtain ⟨g1, g2, g3, -, -⟩ := GJob.group_bounds T.grow.small
  have hgr : X.y.group = X.y.rows * 64 := rfl
  have hrest : X.y.rest = X.y.group := by
    have := hx.hi
    unfold GJob.rest
    exact ite_eq_left (decide_eq_true (by omega))
  obtain ⟨⟨l1, l2⟩, l3⟩ := H.loop.groups
  obtain ⟨l4, l5⟩ := l3 hrest
  have hlines : ∀ q, X.grp X.line.1 q → InWords (X.γ.tok X.c.worker) q := fun q hq =>
    lines_words H.loop.tok (l1 q hq)
  have hscr : ∀ q, X.grp X.scr q → InWords (X.γ.tok X.c.worker) q := fun q hq => lines_words H.loop.tok (l4 q hq)
  -- the groups' words
  let f : Nat → Nat → K := fun r l =>
    K.ofLane (UInt64.ofNat (wordOf st.data.dmem (off X.scr (8 * (r * 64 + l))) 8))
  let xs : List K := List.ofFn (n := X.y.rows * 64) fun i => f (i.val / 64) (i.val % 64)
  let ys : List K := List.ofFn (n := X.y.rows * 64) fun i => X.y.msgG x t (i.val / 64) (i.val % 64)
  have hxl : xs.length = X.y.rows * 64 := List.length_ofFn
  have hyl : ys.length = X.y.rows * 64 := List.length_ofFn
  have e8 : 8 * (X.y.rows * 64) = 64 * (8 * X.y.rows) := by omega
  have hxs : KsAt st.data.dmem X.scr xs := by
    refine ProverAsm.Commit.X64.Keep.ksAt_ofFn (by rw [e8]; exact l5) fun r hr l hl i hi => ?_
    have hi8 : i < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hi
    rw [← getD_at _ 0 hi]
    refine lane_byte (fun j hj => ?_) hi8
    show (st.data.dmem.get? (X.scr + BitVec.ofNat 64 (8 * (r * 64 + l)) + BitVec.ofNat 64 j)).isSome
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨b, hb', hin⟩ := hscr _ (ProverAsm.Runtime.inRange_ofLt
      (show 8 * (r * 64 + l) + j < 64 * (8 * X.y.rows) by omega))
    exact (H.loop.foot _ (.inr (.inr (.inr ⟨b, hb', .inl trivial, hin⟩)))).1
  have hys : KsAt st.data.dmem X.line.1 ys :=
    ProverAsm.Commit.X64.Keep.ksAt_ofFn (by rw [e8]; exact l2) fun r hr l hl => hG.bytes hr hl
  -- the arguments
  let a : RunLayersArgs := ⟨X.y.gp.layer + X.y.gp.g, X.scr, xs, some (X.line.1, ys), 64, X.y.gp.layer, X.y.gp.layer, bl,
    none⟩
  have hbuf : ∀ q, InRange X.scr (8 * xs.length) q → X.grp X.scr q := fun q hq => by
    rw [hxl, e8] at hq
    exact hq
  have hsrc : ∀ q, InRange X.line.1 (8 * ys.length) q → X.grp X.line.1 q := fun q hq => by
    rw [hyl, e8] at hq
    exact hq
  have hbw : ∀ q, InRange X.scr (8 * xs.length) q → InWords (X.γ.tok X.c.worker) q := fun q hq => hscr q (hbuf q hq)
  have hb0 : 0 < 8 * xs.length := by omega
  have hs0 : 0 < 8 * ys.length := by omega
  have off_lines : ∀ q, InWords (X.γ.tok X.c.worker) q → ¬ scratchRet st.data S q := fun q hq hs =>
    H.loop.off T.site T.co (.inr hq) (h3 q hs)
  have hmc : ∀ q, InRange (gotAddr "memcpy") 8 q → X.y.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hstk : ∀ i v, (8 * i, v) ∈ [(8, 64), (16, X.y.gp.layer), (24, X.y.gp.layer), (32, bl), (40, 0)] →
      stackArg st.data i = v := fun i v h => by
    show wordOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 (8 * i)) 8 = v
    rw [hsp]
    exact (hargs (8 * i, v) h).2
  have hsub : bl < 2 ^ X.y.gp.layer := by
    have hB : 0 < X.y.gp.B := Nat.two_pow_pos _
    have hbd := (hx.bounds hok).2
    have hdom := T.lane.dom
    have e : 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * X.y.gp.B := by
      show 2 ^ X.y.gp.D = 2 ^ X.y.gp.layer * 2 ^ (X.y.gp.D - X.y.gp.layer)
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_trans (Nat.le_add_right _ _) hok.layer_g)]
    rw [e] at hdom
    exact Nat.lt_of_mul_lt_mul_right (a := X.y.gp.B) (by omega)
  have hrows : 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer) = X.y.rows := by
    rw [Nat.add_sub_cancel_left]
    rfl
  have hw : ∀ q, InWords (X.γ.tok X.c.worker) q → jWr X.D True X.y.W X.c X.m0 X.γ q := fun q ⟨b, hb, hin⟩ =>
    .inr (.inr (.inr ⟨b, hb, .inl trivial, hin⟩))
  obtain ⟨h0, h560⟩ := T.deep H
  have hargm : ∀ i < 48, scratchRet X.m0 X.D.S (off (rspOf st.data) 8 + BitVec.ofNat 64 i) := fun i hi => by
    show scratchRet X.m0 X.D.S (rspOf st.data + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [hsp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dn_in h0 h560 (ProverAsm.Runtime.inRange_ofLt (by omega))
  have hP : RunLayersWidePre S X.y.gp.D X.y.ev X.y.tb a st.data := by
    refine ⟨hdf, ?_, hst, (T.tabs H h3 hb0 hbw).1, (T.tabs H h3 hb0 hbw).2, H.loop.got, fun q hq =>
      ⟨fun hs => (T.shared H (hmc q hq)).2 (h3 q hs), fun hb' =>
        (T.site.use (c := X.c) (.inl (hmc q hq))).2.2.1 (H.loop.rt q (hbw q hb'))⟩, ?_, fun r hr => ?_, hsi, ?_, hxs,
      ⟨?_, apart_of hb0 (by omega) fun q hq hs => off_lines q (hbw q hq) hs⟩, ?_, Nat.zero_lt_succ _,
      ⟨hcx, H.loop.nonnull, ?_, hyl.trans hxl.symm, hys, ⟨?_, apart_of hs0 (by omega) fun q hq hs =>
        off_lines q (hlines q (hsrc q hq)) hs⟩, apart_of hs0 hb0 fun q hq hq' =>
          T.scr_off H hrest (hsrc q hq) (hbuf q hq')⟩, ?_, ⟨hstk 1 64 (by simp),
      hstk 2 X.y.gp.layer (by simp), hstk 3 X.y.gp.layer (by simp), hstk 4 bl (by simp), hstk 5 0 (by simp)⟩, rfl,
      fun i hi => (H.loop.foot _ (.inr (.inl (hargm i hi)))).1, ⟨?_, apart_of (by decide) hb0 fun q hq hq' => ?_⟩,
      ⟨Nat.le_refl _, Nat.le_add_right _ _, hok.layer_g, T.lane.dim, hsub⟩⟩
    · have e := dn_toNat h0 h560
      have h16 := H.loop.pre.2.2.2.2.1
      have h1 := h0.1
      rw [hsp, e]
      omega
    · rw [hdi]
      exact H.loop.inv.2.1
    · rw [hdi] at hr
      exact T.table H h3 hb0 hbw r hr
    · show (reg st.data .rdx).toNat = xs.length
      rw [hdx, BitVec.toNat_ofNat, hxl]
      omega
    · show X.scr.toNat + 8 * xs.length ≤ 2 ^ 64
      rw [hxl, e8]
      exact l5
    · show xs.length = 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer) * 64
      rw [hrows, hxl]
    · show (reg st.data .r8).toNat = ys.length
      rw [h8, BitVec.toNat_ofNat, hyl]
      omega
    · show X.line.1.toNat + 8 * ys.length ≤ 2 ^ 64
      rw [hyl, e8]
      exact l2
    · show (reg st.data .r9).toNat = X.y.gp.layer + X.y.gp.g
      have := hok.layer_g
      have := T.lane.dim
      rw [h9, BitVec.toNat_ofNat]
      omega
    · have e := dn_toNat h0 h560
      have h1 := h0.1
      have h2 := h0.2.1
      show (rspOf st.data).toNat + 56 ≤ 2 ^ 64
      rw [hsp, e]
      omega
    · -- the arguments are on the claim's stack, and the buffer is in the worker's lines
      have h := hargm (q - off (rspOf st.data) 8).toNat hq
      rw [BarFix.at_off] at h
      exact H.loop.off T.site T.co (.inr (hbw q hq')) h
  -- the call's entry has `RunLayersPre`'s clauses on the GOT slot: the source is in the worker's lines too
  have _hG : LayersGot S a st.data := hP.layersGot fun s hs q hq hq' => by
    have hs' : some (X.line.1, ys) = some s := hs
    obtain rfl := Option.some.inj hs'
    exact (T.site.use (c := X.c) (.inl (hmc q hq))).2.2.1 (H.loop.rt q (hlines q (hsrc q hq')))
  have hval : ∀ r < X.y.rows, ∀ l < 64, layersWide X.y.gp.D a r l = X.y.blockG bl x t r l := fun r hr l hl =>
    blockG_eq hok hx (buf := lanesOf 64 xs) (src := lanesOf 64 ys)
      (fun i hi j hj => lanes_ofFn (R := X.y.rows) (fun r l => X.y.msgG x t r l) hi hj)
      (fun i j hj => ite_eq_right (Nat.not_lt.mpr hj)) hr hl
  subst eS
  have R := hR X.y.gp.D X.y.ev X.y.tb a X.D.rt (jRd X.D True (fun _ => X.y.R) X.y.W X.c X.m0 X.γ)
    (jWr X.D True X.y.W X.c X.m0 X.γ) st.data hP ?rd ?wr
  case rd =>
    intro q hq
    rcases hq with ⟨r, hr, hq⟩ | ⟨s, hs, hq⟩ | hq | hq | hq | hq
    · refine .inl (.inl ?_)
      rcases List.mem_append.mp hr with hr | hr
      · rw [hdi] at hr
        exact ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact ⟨(addrOf u.1, u.2.length), List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨u, List.mem_append_left _ hu, rfl⟩)), hq⟩
    · have hs' : some (X.line.1, ys) = some s := hs
      cases hs'
      exact .inr (.inr (hw q (hlines q (hsrc q hq))))
    · exact .inl (hmc q hq)
    · exact .inr (.inr (hw q (hbw q hq)))
    · exact .inr (.inr (.inr (.inl (h3 q hq))))
    · have hlt : (q - off (rspOf st.data) 8).toNat < 48 := hq
      rw [← BarFix.at_off (off (rspOf st.data) 8) q]
      exact .inr (.inr (.inr (.inl (hargm _ hlt))))
  case wr =>
    intro q hq
    rcases hq with hq | hq
    · exact hw q (hbw q hq)
    · exact .inr (.inl (h3 q (BarFix.toRet hq)))
  · have es : (⟨st.data, Kraken.label! runLayersLabel⟩ : MachineState) = st := by
      show _ = (⟨st.data, st.pc⟩ : MachineState)
      rw [hpc]
      rfl
    rw [es] at R
    refine Eventually.monoR R fun s hs => ?_
    obtain ⟨p1, p2, P⟩ := hs
    · refine .inr ⟨⟨p1.trans hret, p2, P.df, P.saved.1, P.saved.2, P.same.mono fun q hq => ?_⟩,
        GroupAt.of_bytes fun r hr l hl => ?_⟩
      · rcases hq with hq | hq
        · exact .inl (hbuf q hq)
        · exact .inr (.inl (hlow q hq))
      · have h := P.rows r (by
          show r < 2 ^ (X.y.gp.layer + X.y.gp.g - X.y.gp.layer)
          rw [hrows]
          exact hr) l hl
        rw [hval r hr l hl] at h
        exact h

end

end LoopCx

end

#guard_axioms runLayersPre_dim
#guard_axioms LoopCx.layers_call

end ProverX64V3Clmul.Ntt.GatheredRun
