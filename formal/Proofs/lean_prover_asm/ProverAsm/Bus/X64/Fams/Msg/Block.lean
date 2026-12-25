module

public import ProverAsm.Bus.X64.Fams.Msg.RunStep
public import ProverAsm.Bus.X64.Fams.Msg.Panic
public import ProverAsm.Bus.X64.Fams.Msg.Body.Defs
public import ProverAsm.Bus.X64.Fams.Row
public import ProverAsm.Bus.X64.Rms.BlockEnd

/-!
# `fold_and_message_scalar`'s task: a block's head and its pair's bounds

As `round_message_scalar`'s (`Rms.k142_step`, `Rms.h0_step`): the blocks' head `k459` enters the
block's pairs' loop at its head `h994` (`BlkF`: the block's words, the pair, `8 (pair - first)`,
`2 pair + 1`, its first row in the stage; the accumulators the block's terms, `Rms.sumAt`). At the
head the code checks the pair's index into `lo` (`lo`'s panic otherwise) and its rows within the stage,
reads `lo[idx]` (`k1004`, `QK1004`), then checks its second row against the rows: in the stage (`b501s`)
or the identity row (`b501o`).

The position from `first` on (`RunF.fst`) and below `first + 16` keeps the pair's rows within the stage:
the stage's checks never fail.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_low edgeOk2_low ptr_word)
open ProverAsm.Bus.X64.LayoutTables (esBytes_length)
open ProverAsm.Bus.X64.Coarsen (add64 ult64 eq64)
open ProverAsm.Bus.X64.Rms (RD pairX xsD_one)
open ProverAsm.Bus.X64.Rms (σE keeps keeps_eval keeps_sub totG runG lkAll lkAll_eval QF RS Fh0 accG sumAt
  BlkW accInv_zero accInv_congr sumAt_self ofNat_of_toNat shr_toNat next_toNat lo_addr totAt
  runSumAt mul8)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- The ghosts a run's invariant reads. -/
def runFG : List Nat := lfG ++ totG ++ runG ++ runKG ++ [3]

/-- The ghosts the pairs' loop's invariant reads. -/
def blkFG : List Nat := runFG ++ blkKG ++ pairKG

/-- **The pairs' loop's head** at pair `p` of the block from `p0`: the run's invariant from `p0`, the
block's words (its end in ghost 52), the pair in R13, `8 (p - first)` in R9, `2 p + 1` in R14, its first
row in the stage in R15 (ghost 39 the stage less `192 · first`). -/
structure BlkF [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p0 p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : RunF pairs identityPairs eq V index m0 p0 g d
  w : BlkW 52 eq p0 g
  cur : (g 54).toNat = p
  le : p0 ≤ p
  lt : p < (g 52).toNat
  r9 : g 61 = BitVec.ofNat 64 (8 * (p - 16 * index))
  r14 : g 62 = BitVec.ofNat 64 (2 * p + 1)
  r15 : g 63 = g 39 + BitVec.ofNat 64 (192 * p)

/-- **The pairs' loop's head** (`h994`): the accumulators the block's terms `p0 … p`. -/
def QH4 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p0 p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkF pairs identityPairs eq V index m0 p0 p g d ∧ Rms.AccInv Fh0 g (sumAt eq V p0 p)

/-- **The pair's low factor read** (`k1004`): its index in `lo`, region 17 at `lo + 24 · idx`
(ghost 108). -/
def QK1004 [Kraken.Labels] (pairs : Nat) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (V : Array E)
    (index : Nat) (m0 : MachineData) (p0 p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QH4 pairs identityPairs eq V index m0 p0 p g d ∧ p % 2 ^ eq.loBits < eq.lo.size ∧
    g 108 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits))

/-- The stage's element `e`: the task's folded rows' (`stageVal`) below the rows' end, zero past it. -/
def stEl (values : Array E) (r : E) (identity : List (Nat × Nat)) (pairs rows index e : Nat) : E :=
  if e < 4 * (min (2 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) rows - 32 * index)
  then stageVal values r identity index e else 0

/-- **The message part's pairs' scalars**: pair `p`'s first row its row of the stage, its second row
the stage's next row when the rows hold it, else the identity row; zero before the task's first pair. -/
def famsV (values : Array E) (r : E) (identity : List (Nat × Nat)) (pairs rows index : Nat) : Array E :=
  Array.ofFn (n := 8 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs) fun i =>
    if i.1 < 128 * index then 0
    else if i.1 % 8 < 4 ∨ 2 * (i.1 / 8) + 1 < rows then stEl values r identity pairs rows index (i.1 - 128 * index)
    else 1

/-- The pair's second row from the region `sec`: 19 in the stage, 5 the identity row, or none past
the loads. -/
def SecOk (sec : Option Nat) (p rows : Nat) : Prop :=
  (sec = some 19 ∧ 2 * p + 1 < rows) ∨ (sec = some 5 ∧ rows ≤ 2 * p + 1) ∨ sec = none

/-- The pair's arithmetic: its scalars, its low factor. -/
def pairR4 (V : Array E) (eq : SplitEq) (p : Nat) : Arith RD :=
  msgArith none (pairX V p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)

/-- **The pair's body** at a cut with the facts `F`: `lo[idx]` (ghost 108), the first row (109) R15's,
the second (110) 96 bytes past it when in the stage. -/
def QB4 [Kraken.Labels] (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (index : Nat) (m0 : MachineData) (p0 p : Nat)
    (sec : Option Nat) (F : List (Nat × Fact RD)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkF pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0 p g d ∧
    p % 2 ^ eq.loBits < eq.lo.size ∧ g 108 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)) ∧
    g 109 = g 63 ∧ (sec = some 19 → g 110 = g 63 + BitVec.ofNat 64 96) ∧ SecOk sec p rows ∧
    FactsHold (pairR4 (famsV values r identity pairs rows index) eq p) F g ∧
    Rms.AccInv Fh0 g (sumAt eq (famsV values r identity pairs rows index) p0 p)

/-- The kinds of the pair's body's regions, its first row `j` rows into the stage: `lo[idx]`, the first
row (`ksPairO`), the second (`ksPair`). -/
def ksPairO (j : Nat) : List Kd := ksL 712 ++ [.rd, .stk (3024 - 192 * j) (3120 - 192 * j)]
def ksPair (j : Nat) : List Kd := ksPairO j ++ [.stk (2928 - 192 * j) (3024 - 192 * j)]

theorem b501s_kinds : ∀ j < 16, kindsOk b501s (ksPair j) 18 = true := by decide +kernel
theorem b501o_kinds : ∀ j < 16, kindsOk b501o (ksPairO j) 18 = true := by decide +kernel

theorem h994_kinds : kindsOk h994 (ksL 712) 17 = true := by decide +kernel
theorem k1004_kinds : kindsOk k1004 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem p1352_kinds : kindsOk p1352 (ksL 712) 17 = true := by decide +kernel

theorem totAt_runFG : ∀ q ∈ totAt, q.1 ∈ runFG := by decide
theorem runSumAt_runFG : ∀ q ∈ runSumAt, q.1 ∈ runFG := by decide
theorem runFG_blkFG : ∀ j ∈ runFG, j ∈ blkFG := by decide

end

/-! ## The invariants read only the loops' ghosts -/

public section
variable [Kraken.Labels] {pairs : Nat} {identityPairs : List (Nat × Nat)} {eq : SplitEq} {V : Array E}
  {index : Nat} {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem LF.congr (h : ∀ j ∈ runFG, g' j = g j) (hL : LF identityPairs eq m0 g) : LF identityPairs eq m0 g' := by
  obtain ⟨a, b, c, e, f, i, l, n, o⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h 56 (by decide), h 57 (by decide), h 51 (by decide), h 40 (by decide), h 46 (by decide),
      h 41 (by decide), h 47 (by decide), h 39 (by decide), h 22 (by decide), h 3 (by decide), h 53 (by decide)] <;>
    assumption

theorem RunF.congr {p : Nat} (h : ∀ j ∈ runFG, g' j = g j) (hR : RunF pairs identityPairs eq V index m0 p g d) :
    RunF pairs identityPairs eq V index m0 p g' d' := by
  obtain ⟨hL, hf, pe, eW, j', T, S, hit, hmsg, hT, hS⟩ := hR
  have e42 := h 42 (by decide)
  have e32 := h 32 (by decide)
  refine ⟨hL.congr h, hf, by rw [e42]; exact pe, by rw [e42, e32]; exact eW, j', T, S, ?_, by rw [e42, e32]; exact hmsg,
    fun q hq => by rw [h _ (totAt_runFG q hq)]; exact hT q hq, fun q hq => by rw [h _ (runSumAt_runFG q hq)]; exact hS q hq⟩
  rw [e42, e32, h 43 (by decide), h 48 (by decide), h 37 (by decide), h 38 (by decide)]
  exact hit

theorem BlkF.congr {p0 p : Nat} (h : ∀ j ∈ blkFG, g' j = g j) (hK : BlkF pairs identityPairs eq V index m0 p0 p g d) :
    BlkF pairs identityPairs eq V index m0 p0 p g' d' :=
  ⟨hK.run.congr fun j hj => h j (runFG_blkFG j hj), hK.w.congr (by decide) h, by rw [h 54 (by decide)]; exact hK.cur,
    hK.le, by rw [h 52 (by decide)]; exact hK.lt, by rw [h 61 (by decide)]; exact hK.r9,
    by rw [h 62 (by decide)]; exact hK.r14, by rw [h 63 (by decide), h 39 (by decide)]; exact hK.r15⟩

end

/-! ## Words -/

public section

/-- `8 (p - 16 i)`, as the code computes it: `-(i << 7) + p · 8`. -/
theorem r9_val {x y : BitVec 64} {i p : Nat} (hx : x.toNat = i) (hy : y.toNat = p) (hle : 16 * i ≤ p) :
    BinOp.apply .add .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 7)))
      (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8)) = BitVec.ofNat 64 (8 * (p - 16 * i)) := by
  rw [add64, neg64, shl_lit x 7 rfl, mul8, shl_ofNat, hx, hy,
    show 2 ^ 3 * p = 2 ^ 7 * i + 8 * (p - 16 * i) by omega, BitVec.ofNat_add, neg_add_cancel_left]

/-- `2 p + 1`, as the code computes it. -/
theorem r14_val {y : BitVec 64} {p : Nat} (hy : y.toNat = p) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 y (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (2 * p + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hy]
  omega

/-- `192 p`, as the code computes it: `(p + 2 p) << 6`. -/
theorem r15_val {y : BitVec 64} {p : Nat} (hy : y.toNat = p) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 y (BinOp.apply .mul .W64 y (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) =
      BitVec.ofNat 64 (192 * p) := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hy]
  omega

/-- The pair's first row's address: the stage plus `24 · 8 (p - first)`. -/
theorem stg_row {b x : BitVec 64} {i p : Nat} (hx : x.toNat = i) (hle : 16 * i ≤ p) :
    stgV b x + BitVec.ofNat 64 (192 * p) = b + BitVec.ofNat 64 712 + BitVec.ofNat 64 (24 * (8 * (p - 16 * i))) := by
  unfold stgV
  rw [add64, add64, neg64, add64, shl_lit x 10 rfl, mul2, hx,
    show 192 * p = 2 ^ 10 * i + 2 ^ 10 * i * 2 + 24 * (8 * (p - 16 * i)) by omega, BitVec.ofNat_add, BitVec.ofNat_add,
    show BitVec.ofNat 64 (2 ^ 10 * i * 2) = BitVec.ofNat 64 (2 ^ 10 * i) * 2#64 from BitVec.ofNat_mul _ _]
  abel

/-- **The pair's scalars**: its first row the stage's, its second the stage's or the identity's. -/
theorem famsV_get {values : Array E} {r : E} {identity : List (Nat × Nat)} {pairs rows index p c : Nat}
    (h1 : 16 * index ≤ p) (h2 : p < min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs)
    (hc : c < 8) :
    pairX (famsV values r identity pairs rows index) p c =
      if c < 4 ∨ 2 * p + 1 < rows then stEl values r identity pairs rows index (8 * (p - 16 * index) + c) else 1 := by
  have hi : 8 * p + c < 8 * min (index * LayerState.pairsPerTask + LayerState.pairsPerTask) pairs := by omega
  rw [pairX, Array.getD_eq_getD_getElem?, famsV, Array.getElem?_ofFn]
  simp only [hi, ↓reduceDIte, Option.getD_some, show ¬8 * p + c < 128 * index by omega, show (8 * p + c) % 8 = c by omega,
    show (8 * p + c) / 8 = p by omega, show 8 * p + c - 128 * index = 8 * (p - 16 * index) + c by omega, ite_false]

/-- The pair's low factor's address from the pair in R13, as the code computes it. -/
theorem loAt4_val [Kraken.Labels] {env : Env} {lo : BitVec 64} {p n : Nat} (h46 : env.vars 46 = lo)
    (h47 : env.vars 47 = BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n))
    (hn : n < 64) (h54 : (env.vars 54).toNat = p) : loAt.eval env = lo + BitVec.ofNat 64 (24 * (p % 2 ^ n)) := by
  rw [← h46]
  exact lo_addr h47 hn h54

end

/-! ## The `SplitEq`'s buffers -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The `SplitEq`'s `lo` and `hi` at the entry, within the bytes the task reads. -/
theorem eq_bufs (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) :
    EsAt m0.dmem (eqLo m0) eq.lo.toList ∧ Within inp (eqLo m0) (24 * eq.lo.size) ∧
      EsAt m0.dmem (eqHi m0) eq.hi.toList ∧ Within inp (eqHi m0) (24 * eq.hi.size) := by
  obtain ⟨a, b, c, v, x, ip, e, o, -, -, -, -, -, -, h6, -, -, -, -, -, -, -, ⟨-, -, lp, hp, hlo, hhi, wlo, whi⟩,
    -⟩ := env_m0 hpre
  have e6 : objA m0 6 = e := ptr_word h6
  have elo : eqLo m0 = lp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hlo; rw [eqLo, e6]; exact ptr_word h8
  have ehi : eqHi m0 = hp := by
    obtain ⟨⟨_, -, h8, -⟩, -⟩ := hhi; rw [eqHi, e6]
    have := ptr_word h8; rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [elo, ehi]
  exact ⟨hlo.2, wlo, hhi.2, whi⟩

/-- An input's scalar `i`: read-only data. -/
theorem es_inK {a : BitVec 64}
    {xs : List E} (hes : EsAt m0.dmem a xs) (hw : Within inp a (24 * xs.length)) {i : Nat} (hi : i < xs.length) :
    InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd
      (a + BitVec.ofNat 64 (24 * i)) 24 := by
  have hnw := hes.1
  have hm := ProverAsm.Bus.X64.Fams.bytesAt_mapped hes.2
  rw [esBytes_length] at hm
  unfold NoWrap at hnw
  refine inK_inp (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun t ht => ?_)
    (fun t ht => ?_)
  · have := hm (24 * i + t) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  · have := hw (24 * i + t) (by omega)
    show inp (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 t)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact this

/-- **An input's scalar `i`'s limb `j`**, loaded at a cut from `f` on. -/
theorem es_load (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {a : BitVec 64}
    {xs : List E} (hes : EsAt m0.dmem a xs) (hw : Within inp a (24 * xs.length)) {i : Nat} (hi : i < xs.length)
    {rg o : Nat} (hb : (A.envAt k g d).base rg + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (24 * i)) {j : Nat}
    (hj : j < 3) : (A.envAt k g d).load rg (o + 8 * j) 8 = lwk j xs[i] := by
  refine load_elem hb (esAt_cut hB (esAt_get hes (List.getElem?_eq_getElem hi)) fun t ht => inp_not_wr hpre hS ?_) hj
  have := hw (24 * i + t) (by simp at ht; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact this

end

/-! ## The blocks' head -/

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- A pair of the run: below `first + 16`, and below `2 ^ 59`. -/
theorem run_lt (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) {V : Array E}
    {p : Nat} {g : Nat → BitVec 64} {d : MachineData} (tq : TQ pairs rows index m0 g)
    (hR : RunF pairs identityPairs eq V index m0 p g d) : p < 16 * index + 16 ∧ p < 2 ^ 59 := by
  have := hR.pe; have := hR.eW; have t := tq.1
  have := (sizes hpre).2.1
  simp only [LayerState.pairsPerTask] at t
  omega

/-- **The pair's aliases**: `lo[idx]` at `loAt`, the first row at R15's ghost. -/
theorem pair_al {B : Cut2} (hB17 : B.rs[17]? = some (108, 24)) (hB18 : B.rs[18]? = some (109, 96))
    (hBr : B.rs.take 17 = baseRs 712) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) (h60 : g 60 = objA m0 1)
    (hL : LF identityPairs eq m0 g) {p : Nat} (h54 : (g 54).toNat = p)
    (h108 : g 108 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits))) (h109 : g 109 = g 63)
    (hbits : eq.loBits < 64) :
    ∀ q ∈ pairAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [pairAl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | rfl | rfl
  · exact task_alias hBr hB h60 q (by simpa using hq)
  · show loAt.eval _ = _ + BitVec.ofInt 64 0
    rw [ProverAsm.Bus.X64.Rms.base_of hB17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h108]
    exact loAt4_val hL.loP (by show g 47 = _; rw [hL.mask, ofNat_of_toNat hL.bits]) hbits h54
  · show g 63 = _ + BitVec.ofInt 64 0
    rw [ProverAsm.Bus.X64.Rms.base_of hB18, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h109]

/-- **The blocks' head**: the block from the pair `p0` in R13, its pairs' loop at `p0`. -/
theorem k459_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 k459
      (QK4 pairs identityPairs eq V index m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 h994
      (QH4 pairs identityPairs eq V index m0 (g 54).toNat (g 54).toNat) g' st' ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, hR⟩ := hA.p
  have hfx := hA.fixed
  have hL := hR.lf
  have hbits : eq.loBits < 64 := hpre.2.2.2.2.2.2.2.1
  have g41 : g 41 = BitVec.ofNat 64 eq.loBits := ofNat_of_toNat hL.bits
  obtain ⟨-, hsm⟩ := run_lt hpre tq hR
  let env := k459.envAt k g st.data
  have hnx : (next4.eval env).toNat = ((g 54).toNat / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits := by
    show (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 54) (g 41)) (BitVec.ofNat 64 1))
      (g 41)).toNat = _
    rw [g41]; exact next_toNat rfl (lt_trans hsm (by decide)) hbits
  have hbe : (bend4.eval env).toNat = eq.blockEnd (g 42).toNat (g 54).toNat := by
    rw [show bend4 = ProverAsm.Bus.X64.Rms.minS next4 (.var 42) from rfl, ProverAsm.Bus.X64.Rms.minS_toNat, hnx]
    show min _ (g 42).toNat = _
    simp only [SplitEq.blockEnd]; exact Nat.min_comm _ _
  have hlt : (g 54).toNat < eq.blockEnd (g 42).toNat (g 54).toNat := eq.lt_blockEnd hR.pe
  refine At2.walk hp hA (cuts := [h994.i, e1034.i]) (jt := jumpTargets) w459 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block empty: excluded
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 54) (bend4.eval env)) = true at c
    rw [ult64, hbe] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hlt c
  · have hok := e459_1
    have ht := t459_h
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hl, hacc⟩, hk⟩, hf⟩ := ht
    set σ := σE w459.S1 h994 17 34
    have kv : ∀ j ∈ lfG ++ totG ++ runG ++ runKG, gOf σ env j = g j := fun j hj => by rw [keeps_eval hk hj]; rfl
    have h3 : gOf σ env 3 = g 3 := by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
    have hrun : ∀ j ∈ runFG, gOf σ env j = g j := fun j hj => by
      simp only [runFG, List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact kv j (by simp only [List.mem_append]; exact hj)
      · exact h3
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ [(54, .var 54),
        (61, .bin .add .W64 (.var 53) (.bin .mul .W64 (.var 54) (.lit 8))),
        (62, .bin .add .W64 (.bin .mul .W64 (.var 54) (.lit 2)) (.lit 1)),
        (63, .bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 54) (.bin .mul .W64 (.var 54) (.lit 2)))
          (.lit 6))), (52, bend4), (44, next4), (45, blk4)] → gOf σ env j = T.eval env :=
      fun _ _ h => lkAll_eval hl h
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := k459) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g54 : gOf σ env 54 = g 54 := by rw [lv 54 (.var 54) (by simp)]; rfl
    have g42 : gOf σ env 42 = g 42 := kv 42 (by decide)
    refine .done _ ⟨_, fstep hpre hS hA (fun h => h.1) (A := k459) (B := h994) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712) h994_kinds rfl
      (fun j b len hj h => absurd (no_new (B := h994) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq)
      ⟨tq', mq', ⟨hR.congr hrun, ⟨?_, ?_, ?_⟩, by rw [g54], le_rfl, ?_, ?_, ?_, ?_⟩, ?_⟩, g42⟩
    · rw [lv 52 bend4 (by simp), g42, hbe]
    · rw [lv 44 next4 (by simp), hnx]
    · rw [lv 45 blk4 (by simp)]
      show (BinOp.apply .shr .W64 (g 54) (g 41)).toNat = _
      rw [g41, shr_toNat hbits]
    · rw [lv 52 bend4 (by simp), hbe]; exact hlt
    · rw [lv 61 (.bin .add .W64 (.var 53) (.bin .mul .W64 (.var 54) (.lit 8))) (by simp)]
      show BinOp.apply .add .W64 (g 53) (BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 8)) = _
      rw [hL.neg]
      exact r9_val (g3_index hpre hfx) rfl hR.fst
    · rw [lv 62 (.bin .add .W64 (.bin .mul .W64 (.var 54) (.lit 2)) (.lit 1)) (by simp)]
      exact r14_val rfl
    · rw [lv 63 (.bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 54)
        (.bin .mul .W64 (.var 54) (.lit 2))) (.lit 6))) (by simp), kv 39 (by decide)]
      show BinOp.apply .add .W64 (g 39) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 54)
        (BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = _
      rw [add64, r15_val rfl]
    · rw [sumAt_self]
      exact accInv_zero fun j hj => by
        rw [lkAll_eval hacc (j := j) (T := .lit 0) (List.mem_map.mpr ⟨j, hj, rfl⟩)]; rfl


/-- A pair of the block: from `first`, below `first + 16` and `2 ^ 59`. -/
theorem pair_lt (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) {V : Array E}
    {p0 p : Nat} {g : Nat → BitVec 64} {d : MachineData} (tq : TQ pairs rows index m0 g)
    (hK : BlkF pairs identityPairs eq V index m0 p0 p g d) : 16 * index ≤ p ∧ p < 16 * index + 16 ∧ p < 2 ^ 59 := by
  have := hK.run.fst; have := hK.le; have := hK.lt; have := hK.run.eW; have t := tq.1
  have hb : (g 52).toNat ≤ (g 42).toNat := by rw [hK.w.bend]; exact eq.blockEnd_le _ _
  have := (sizes hpre).2.1
  simp only [LayerState.pairsPerTask] at t
  omega

/-- **The pairs' loop's head**: `lo`'s index checked (a panic otherwise), `lo[idx]` read. -/
theorem h994_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) (V : Array E) {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 h994
      (QH4 pairs identityPairs eq V index m0 p0 p) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtM pairs rows identity values r identityPairs eq dst
      index S k m0 k1004 (QK1004 pairs identityPairs eq V index m0 p0 p) g' st' ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, hK, hacc⟩ := hA.p
  have hfx := hA.fixed
  have hL := hK.run.lf
  have hbits : eq.loBits < 64 := hpre.2.2.2.2.2.2.2.1
  have g41 : g 41 = BitVec.ofNat 64 eq.loBits := ofNat_of_toNat hL.bits
  obtain ⟨hp0, hp16, hsm⟩ := pair_lt hpre tq hK
  let env := h994.envAt k g st.data
  have h47 : g 47 = BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 eq.loBits) := by
    rw [hL.mask, g41]
  have hidx : (idxS.eval env).toNat = p % 2 ^ eq.loBits := by
    show (BinOp.apply .and .W64 (UnOp.apply .not .W64 (g 47)) (g 54)).toNat = _
    rw [h47, ProverAsm.Bus.X64.Rms.idx_toNat _ hbits, hK.cur]
  have h61 : (g 61).toNat = 8 * (p - 16 * index) := by rw [hK.r9, BitVec.toNat_ofNat]; omega
  refine At2.walk hp hA (cuts := [k1004.i, p1315.i, p1352.i]) (jt := jumpTargets) w994
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `lo`'s index past its length: the panic
    exact (p1352_step hp (fstep hpre hS hA (fun h => h.1) (A := h994) (B := p1352) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc e994_0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok f994_p).1 (by decide) (fOk.ok f994_p).2 (ksL 712) p1352_kinds rfl
      (fun j b len hj h => absurd (no_new (B := p1352) rfl hj h) id) (fun _ q hq => by cases hq)
      (fun q hq => by cases hq) (Q' := fun _ _ => True) trivial)).mono fun _ h => .inl h
  · -- the pair's rows past the stage: excluded
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 61) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 129)) = true at c
    rw [ult64, add64, BitVec.toNat_add, h61] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat] at c
    omega
  · -- `lo[idx]`
    have c1 := hc.2.1
    beta_reduce at c1
    change (!CmpOp.apply .ult .W64 (idxS.eval env) (g 51)) = false at c1
    rw [ult64, hidx, hL.loN] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    have hok := e994_2
    have ht := t994_k
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    set σ := σE w994.S1 k1004 17 34
    have kv : ∀ j ∈ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG, gOf σ env j = g j :=
      fun j hj => by rw [keeps_eval hk hj]; rfl
    have h3 : gOf σ env 3 = g 3 := by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
    have hsub : ∀ j ∈ blkFG, j = 3 ∨ j ∈ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG := by decide
    have hall : ∀ j ∈ blkFG, gOf σ env j = g j := fun j hj => by
      rcases hsub j hj with rfl | h
      · exact h3
      · exact kv j h
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := h994) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have lo := eq_bufs hpre
    have g108 : gOf σ env 108 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)) := by
      rw [lkAll_eval hl (j := 108) (T := loAt) (by simp)]
      exact loAt4_val hL.loP h47 hbits hK.cur
    refine .done _ (.inr ⟨_, fstep hpre hS hA (fun h => h.1) (A := h994) (B := k1004) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (fOk.ok hf).1 (by decide) (fOk.ok hf).2 (ksL 712 ++ [.rd]) k1004_kinds rfl (fun j b len hj h => ?_)
      (fun hB' q hq => ?_) (fun q hq => by cases hq)
      ⟨tq', mq', ⟨hK.congr hall, accInv_congr (fun j hj => kv j (by simp only [List.mem_append]; tauto)) hacc⟩,
        c1, g108⟩, kv 42 (by decide)⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := k1004) rfl hj h
      rw [g108]
      exact ⟨es_inK lo.1 (by simpa using lo.2.1) (by simpa using c1), by decide⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact task_alias rfl hB' tq'.2.2 q hq
      simp only [List.mem_singleton] at hq
      subst hq
      show loAt.eval _ = _ + BitVec.ofInt 64 0
      rw [ProverAsm.Bus.X64.Rms.base_of (j := 108) (n := 24) rfl, g108, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact loAt4_val (by show gOf σ env 46 = _; rw [kv 46 (by decide)]; exact hL.loP)
        (by show gOf σ env 47 = _; rw [kv 47 (by decide)]; exact h47) hbits
        (by show (gOf σ env 54).toNat = _; rw [kv 54 (by decide)]; exact hK.cur)


/-- A row of the stage, `hi` bytes below the entry's RSP: outer memory of the band `[lo, hi)`. -/
theorem row_inK (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {b : BitVec 64} {lo hi : Nat} (hb : b.toNat = (rspOf m0).toNat - hi) (hlo : lo + 96 = hi) (h48 : 48 ≤ lo)
    (hhi : hi ≤ 3120) : InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (.stk lo hi) b 96 := by
  have hst := TaskPre.stack hpre.1
  exact inK_stk hpre.1 (by omega) h48 (by omega) (by omega) (by omega)

/-- **The pair's bounds and rows**: its second row in the stage when the rows hold it (`b501s`), else
the identity row (`b501o`). -/
theorem k1004_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 k1004
      (QK1004 pairs identityPairs eq (famsV values r identity pairs rows index) index m0 p0 p) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (AtM pairs rows identity values r identityPairs eq dst index S k m0 b501s
        (QB4 pairs rows identity values r identityPairs eq index m0 p0 p (some 19) Fb501) g' st' ∨
      AtM pairs rows identity values r identityPairs eq dst index S k m0 b501o
        (QB4 pairs rows identity values r identityPairs eq index m0 p0 p (some 5) Fb501) g' st') ∧ g' 42 = g 42) st := by
  obtain ⟨hB, tq, mq, ⟨hK, hacc⟩, hidx, h108⟩ := hA.p
  have hfx := hA.fixed
  have hL := hK.run.lf
  obtain ⟨hp0, hp16, hsm⟩ := pair_lt hpre tq hK
  have hst := TaskPre.stack hpre.1
  let env := k1004.envAt k g st.data
  have h61 : (g 61).toNat = 8 * (p - 16 * index) := by rw [hK.r9, BitVec.toNat_ofNat]; omega
  have h62 : (g 62).toNat = 2 * p + 1 := by rw [hK.r14, BitVec.toNat_ofNat]; omega
  have hrows := (sizes hpre).2.2.1
  obtain ⟨-, e10, -, -⟩ := env_loads (k := k) (A := k1004) hpre (by omega) rfl hB (d := st.data)
  have crow : CmpOp.apply .ult .W64 (g 62) (env.load 10 0 8) = decide (2 * p + 1 < rows) := by
    rw [ult64, e10, h62, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrows]
  have lo := eq_bufs hpre
  have b17 : env.base 17 = eqLo m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)) := by
    rw [ProverAsm.Bus.X64.Rms.base_of (j := 108) (n := 24) rfl, h108]
  have l17 : ∀ j < 3, env.load 17 (8 * j) 8 = lwk j (eq.lo.getD (p % 2 ^ eq.loBits) 0) := fun j hj => by
    have := es_load hpre (by omega) (A := k1004) hB lo.1 (by simpa using lo.2.1) (i := p % 2 ^ eq.loBits)
      (by simpa using hidx) (rg := 17) (o := 0)
      (by rw [b17, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) hj
    rw [Nat.zero_add] at this
    rw [this]
    simp [Array.getD, hidx]
  obtain ⟨ts, -⟩ := stg_toNat hpre hS hfx hB.g22
  have hstg : g 63 = stg g + BitVec.ofNat 64 (24 * (8 * (p - 16 * index))) := by
    rw [hK.r15, hL.stage, stg_row (g3_index hpre hfx) hp0]; rfl
  have t63 : (g 63).toNat = (rspOf m0).toNat - (3120 - 192 * (p - 16 * index)) := by
    rw [hstg, toNat_add_ofNat _ _ (by omega), ts]; omega
  -- the edge to the pair's body, its second row in the stage or the identity row
  have body : ∀ {B : Cut2} {Sy : SState} {st' : MachineState} {sec : Option Nat} {two : Bool}
      (hBr : B.rs = baseRs 712 ++ (if two then pairS else pairO)) (hBal : B.aliases = (.ptr 7 (-8), 8, 0) :: envAl ++ pairAl)
      (hBb : B.bounds = alignB ++ []) (ks : List Kd) (hks : kindsOk B ks 18 = true) (hks0 : ks.take 17 = ksL 712)
      (hk17 : ks.getD 17 .frm = .rd)
      (hk18 : ks.getD 18 .frm = .stk (3024 - 192 * (p - 16 * index)) (3120 - 192 * (p - 16 * index)))
      (hk19 : two = true → ks.getD 19 .frm = .stk (2928 - 192 * (p - 16 * index)) (3024 - 192 * (p - 16 * index)))
      (hm : Match env Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
      (hok : edgeOk2 (σE Sy B 18 34) k1004 B 18 Sy limM = true)
      (hl : lkAll (σE Sy B 18 34) [(109, .var 63), (111, .load 17 0 8), (112, .load 17 8 8), (113, .load 17 16 8)] = true)
      (h110 : two = true → lkAll (σE Sy B 18 34) [(110, .bin .add .W64 (.var 63) (.lit 96))] = true)
      (hk : keeps (σE Sy B 18 34) ([108] ++ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG) = true)
      (hf : fOk (σE Sy B 18 34) k1004 B = true) (hsec : SecOk sec p rows) (hs19 : sec = some 19 → two = true),
      AtM pairs rows identity values r identityPairs eq dst index S k m0 B
        (QB4 pairs rows identity values r identityPairs eq index m0 p0 p sec Fb501) (gOf (σE Sy B 18 34) env) st' ∧
        gOf (σE Sy B 18 34) env 42 = g 42 := by
    intro B Sy st' sec two hBr hBal hBb ks hks hks0 hk17 hk18 hk19 hm hpc hok hl h110 hk hf hsec hs19
    set σ := σE Sy B 18 34
    have kv : ∀ j ∈ [108] ++ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG, gOf σ env j = g j :=
      fun j hj => by rw [keeps_eval hk hj]; rfl
    have h3 : gOf σ env 3 = g 3 := by rw [gOf_low (edgeOk2_low hok) (show 3 < 18 by decide)]; rfl
    have hsub : ∀ j ∈ blkFG, j = 3 ∨ j ∈ [108] ++ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG := by
      decide
    have hall : ∀ j ∈ blkFG, gOf σ env j = g j := fun j hj => by
      rcases hsub j hj with rfl | h
      · exact h3
      · exact kv j h
    have hacc4 : ∀ j ∈ accG, j ∈ [108] ++ pairKG ++ blkKG ++ accG ++ lfG ++ totG ++ runG ++ runKG := by decide
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := k1004) rfl hA.wf hfx hB.g22 hm hok
      (keeps_sub hk (by decide)) tq mq
    have g109 : gOf σ env 109 = g 63 := by rw [lkAll_eval hl (j := 109) (T := .var 63) (by simp)]; rfl
    have g110 : two = true → gOf σ env 110 = g 63 + BitVec.ofNat 64 96 := fun h => by
      rw [lkAll_eval (h110 h) (j := 110) (T := .bin .add .W64 (.var 63) (.lit 96)) (by simp)]
      show BinOp.apply .add .W64 (g 63) (BitVec.ofNat 64 96) = _
      rw [add64]
    have hB18 : B.rs.take 17 = baseRs 712 := by rw [hBr]; rfl
    have hrow := row_inK hpre hS (lo := 3024 - 192 * (p - 16 * index)) t63 (by omega) (by omega) (by omega)
    have hnew : ∀ j b len, 17 ≤ j → (B.regions (gOf σ env))[j]? = some (b, len) →
        InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (ks.getD j .frm) b len ∧
          0 < len := by
      intro j b len hj h
      rw [Cut.regions_get, hBr] at h
      match j, hj, h with
      | 17, _, h =>
        cases two <;> cases h <;>
        · rw [hk17, kv 108 (by decide), h108]
          exact ⟨es_inK lo.1 (by simpa using lo.2.1) (by simpa using hidx), by decide⟩
      | 18, _, h =>
        cases two <;> cases h <;>
        · rw [hk18, g109]
          exact ⟨hrow, by decide⟩
      | 19, _, h =>
        cases two
        · cases h
        · cases h
          rw [hk19 rfl, g110 rfl]
          exact ⟨row_inK hpre hS (by rw [toNat_add_ofNat _ _ (by omega), t63]; omega) (by omega) (by omega) (by omega),
            by decide⟩
      | j + 20, _, h => cases two <;> simp [pairS, pairO, baseRs] at h
    have hfr := fresh_ks hpre hS hA (fun h => h.1) (A := k1004) (B := B) (locA := 712) (locB := 712) rfl hB18
      ⟨by decide, by decide⟩ hm hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1
      (by decide) ks hks hks0 hnew
    refine ⟨fstepF hpre hS hA (fun h => h.1) (A := k1004) (B := B) (locA := 712) (locB := 712) rfl hB18 hBal hBb hm hpc hok
      (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq) (fOk.ok hf).1 (by decide) (fOk.ok hf).2 hfr
      (fun hB' q hq => ?_) (fun q hq => by cases hq)
      ⟨tq', mq', hK.congr hall, hidx, by rw [kv 108 (by decide)]; exact h108, by rw [g109, kv 63 (by decide)],
        fun h => by rw [g110 (hs19 h), kv 63 (by decide)], hsec, ?_,
        accInv_congr (fun j hj => kv j (hacc4 j hj)) hacc⟩, kv 42 (by decide)⟩
    · exact pair_al (by rw [hBr]; cases two <;> rfl) (by rw [hBr]; cases two <;> rfl) hB18 hB' tq'.2.2
        (hL.congr fun j hj => hall j (runFG_blkFG j hj))
        (p := p) (by rw [kv 54 (by decide)]; exact hK.cur) (by rw [kv 108 (by decide)]; exact h108)
        (by rw [g109, kv 63 (by decide)]) hpre.2.2.2.2.2.2.2.1 q hq
    · -- the facts: the accumulators', `lo[idx]`'s limbs
      intro q hq
      simp only [Fb501, Fh0, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ⟨a, -, rfl⟩ | rfl | rfl | rfl
      · trivial
      · show gOf σ env 111 = xsD (Lf.val _ _) (lims _ [RD.w] 0 0)
        rw [xsD_one, lkAll_eval hl (j := 111) (T := .load 17 0 8) (by simp)]
        exact l17 0 (by decide)
      · show gOf σ env 112 = xsD (Lf.val _ _) (lims _ [RD.w] 1 0)
        rw [xsD_one, lkAll_eval hl (j := 112) (T := .load 17 8 8) (by simp)]
        exact l17 1 (by decide)
      · show gOf σ env 113 = xsD (Lf.val _ _) (lims _ [RD.w] 2 0)
        rw [xsD_one, lkAll_eval hl (j := 113) (T := .load 17 16 8) (by simp)]
        exact l17 2 (by decide)
  refine At2.walk hp hA (cuts := [b501s.i, b501o.i, p1322.i]) (jt := jumpTargets) w1004
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the identity row
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 62) (env.load 10 0 8)) = true at c
    rw [crow] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at c
    have ht := t1004_o
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨hl, hk⟩, hf⟩ := ht
    obtain ⟨hA', e42⟩ := body (B := b501o) (two := false) rfl rfl rfl _ (b501o_kinds _ (by omega)) rfl rfl rfl
      (fun h => nomatch h) hm hpc e1004_0 hl
      (fun h => nomatch h) hk hf (.inr (.inl ⟨rfl, c⟩)) (fun h => nomatch h)
    exact .done _ ⟨_, .inr hA', e42⟩
  · -- the rows past the stage: excluded
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 61) (BitVec.ofNat 64 121)) = true at c
    rw [ult64, h61] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat] at c
    omega
  · -- the second row in the stage
    have c := hc.2.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 62) (env.load 10 0 8)) = false at c
    rw [crow] at c
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c
    have ht := t1004_s
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hf⟩ := ht
    obtain ⟨⟨hl, hl110⟩, hk⟩ := hl
    obtain ⟨hA', e42⟩ := body (B := b501s) (two := true) rfl rfl rfl _ (b501s_kinds _ (by omega)) rfl rfl rfl
      (fun _ => rfl) hm hpc e1004_2 hl (fun _ => hl110) hk hf
      (.inl ⟨rfl, c⟩) (fun _ => rfl)
    exact .done _ ⟨_, .inl hA', e42⟩

end

end ProverAsm.Bus.X64.Fams
