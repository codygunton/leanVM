module

public import ProverAsm.Layout.FillJob.Block.Checks
public import ProverAsm.Layout.FillJob.Jump.Facts
public import ProverAsm.Layout.FillJob.Jump.Walks
public import ProverAsm.Layout.FillJob.Block.ClmulLeaf
public import ProverAsm.Layout.FillJob.Block.SiteNext
public import ProverAsm.Contract.Layout.F64Inv
public import ProverAsm.Layout.FillJob.Block.Mul
public import ProverAsm.FieldE.F64
public meta import ProverAsm.Commit.X64.StandardMul
public meta import ProverAsm.Layout.FillJob.Jump.Walks

/-!
# `JUMP`'s block closure: a cut's step, and what the steps share

`StepOk k J n`, cut `n`'s step: from `node n` with its facts the machine reaches the piece's end (`Q`), a stop entry,
or a cut of smaller measure, by steps within the block's `Rd` and `Wr` (`Blk.tr`). `Start J`, the block's start. What
the steps share, on the fills' shared layer (`Block.Cut`, `Block.ClmulLeaf`):

- `walkJ`: a cut's walk; `panic_leaf`, `stop897`: a leaf at the panic of the `pc`'s check (`931`) or of the `Op`'s
  (`897`) reaches a stop, unless the rows' instructions refute it; `no_panic`: `TABLES`' bound checks never fail;
- `reads_same`, `rd_leaf`, `common_leaf`, `buf_leaf`: the bytes the claims read, `Common` and the buffer after a leaf;
- `lut_loads`: the product's lookup; `inv_call`: a call of `F64::inv` from a cut to the cut after it.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff keep regs FrameAt)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpecR InvTablesPost invTables)
open ProverAsm.Bus.X64.LayoutTables (tablesAt_below)
open ProverAsm.Model.Witness.Tables (Buf runRows)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-- The block's start: its precondition, at least 8 bytes of stack. -/
structure Start [Kraken.Labels] (J : Job) : Prop where
  pre : J.Pre shape
  s8 : 8 ≤ J.S
  stops : J.Stops

section
variable [Host]

/-- The heap part of the cuts: none. -/
abbrev H0 : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The piece's end, at `FillPieces.jumpTl` with `FillBlockPost`, or a stop entry. -/
abbrev Q (k : Nat) (J : Job) (st : MachineState) : Prop := Block.Done shape J k FillPieces.jumpTl st

/-- **Cut `n`'s step**: to the end, a stop entry, or a cut of smaller measure. -/
def StepOk (k : Nat) (J : Job) (n : Nat) : Prop :=
  ∀ g st, At2 k J.m0 8 J.Out H0 (node n) (fact J n) g st →
    Eventually (J.tr shape) (fun st' ↦ Q k J st' ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ J n' g' st'.data < μ J n g st.data) st

omit [Host] in
/-- A start ghost of a frame word `o(%rsp)` is the word the start holds there. -/
theorem startG_word [Kraken.Labels] (y : FillEnv) (m0 : MachineData) {x : Nat} (hx : 200 ≤ x) :
    startG y m0 x = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (x - 200))) 8) := by
  simp only [startG, show ¬ x < 18 by omega, hx, ↓reduceIte]

/-- The ghosts an edge keeps: ghost 17 (the frame's base) and the start's (`keepG`). -/
def keepOk (σ : List (Nat × Sym)) : Bool := svKeep σ (17 :: keepG)

/-- **An edge keeps the start's ghosts.** -/
theorem gOf_keep {σ : List (Nat × Sym)} (h : keepOk σ = true) {c : Cut2} {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x : Nat} (hx : x ∈ 17 :: keepG) :
    gOf σ (c.envAt kk g d) x = g x :=
  gOf_of_sv (beq_iff_eq.mp (List.all_eq_true.mp h x hx))

end

/-! ## A cut of the shape -/

/-- A cut of `JUMP`'s shape. -/
abbrev RowCut (c : Cut2) : Prop := shape.IsCut c = true

theorem RowCut.r0 {c : Cut2} (hc : RowCut c) : c.rs[0]? = some (17, frameSize + 8) := isCut_rs hc (by decide)

/-- What the claims read at fixed places: the environment's regions, the read-only data and the bytes `reads`. -/
abbrev Rd (J : Job) [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRegions (fillEnvRegions .jump J.y ++ fillRodata) p ∨ J.a.reads p

theorem Rd.fillReads {J : Job} [Kraken.Labels] {p : BitVec 64} (h : Rd J p) : FillReads .jump J.y J.a p :=
  h.elim .inl fun h => .inr (.inl h)

theorem Rd.isSome {J : Job} [Kraken.Labels] (hJ : Start J) {p : BitVec 64} (h : Rd J p) : (J.m0.dmem.get? p).isSome :=
  FillInv32.isSome hJ.pre.2.1 h.fillReads

/-- **The buffer by bytes** is the buffer. -/
theorem bufIs_iff [Kraken.Labels] {J : Job} (hJ : Start J) {m : MachineData} {buf : Buf 14} :
    J.BufIs m buf ↔ BufAt m.dmem (J.bufA shape) buf := by
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.pre.2.2.2.2.2.2.2.2.1
  refine (bufB_iff ?_).symm
  unfold NoWrap at hnw ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := bufOff) (by decide),
    Nat.mod_eq_of_lt (by simp only [bufOff, frameSize] at hnw ⊢; omega)]
  simp only [bufOff, frameSize] at hnw ⊢
  omega

section
variable [Host] {k : Nat} {J : Job} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {Sy : SState}

/-- **A cut's walk**, its steps the block's. -/
theorem walkJ (hp : Placed code k) (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st)
    {lv : List Leaf} (hw : run code jt cuts c.i c.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (c.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (c.envAt k g st.data) k st' → Eventually (J.tr shape) R st') lv) :
    Eventually (J.tr shape) R st :=
  At2.walkR (J.lift shape) hp hA (cut_in hJ.pre hJ.s8 hc hA) hw hret cont

/-- **A byte the claims read holds the start's** at a cut. -/
theorem reads_same (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st) {p : BitVec 64} (hp : Rd J p) :
    st.data.dmem.get? p = J.m0.dmem.get? p :=
  Block.reads_same hJ.pre hJ.s8 hc hA hp.fillReads

/-- **A byte the claims read after a leaf** in the frame: the start's. -/
theorem rd_leaf (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {b : Bool} (hw : shape.frameOk b Sy = true) {p : BitVec 64}
    (hp : Rd J p) : st'.data.dmem.get? p = J.m0.dmem.get? p :=
  (com_leaf hJ.pre hc hA hC.com hm hw).2.1.reads hJ.pre hJ.s8 (.inl hp.fillReads)

/-- **`Common` after a leaf** in the frame that leaves the live slots, the ghosts `keepG` kept. -/
theorem common_leaf (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {b : Bool} (hw : shape.frameOk b Sy = true) (hC : Common J g st.data)
    {g' : Nat → BitVec 64} (hkg : ∀ x ∈ keepG, g' x = g x) : Common J g' st'.data :=
  .of (com_leaf hJ.pre hc hA hC.com hm hw) fun x hx => (hkg x hx).trans (hC.2.2 x hx)

/-- **The buffer after a leaf** that leaves it alone. -/
theorem buf_leaf (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : shape.frameOk true Sy = true) {buf : Buf 14}
    (hb : J.BufIs st.data buf) : J.BufIs st'.data buf :=
  (bufIs_iff hJ).mpr (Block.buf_leaf (sh := shape) hJ.pre hc hA ((bufIs_iff hJ).mp hb) hm hw)

/-! ## The product's lookup -/

omit [Host] in
/-- `.LCPI426_0` is one of the fills' tables. -/
theorem lut_mem : (".LCPI426_0", ProverAsm.Statement.Commit.X64.nibbleReduceBytes) ∈
    ProverAsm.Statement.Build.X64.tableFillTables := by
  unfold ProverAsm.Statement.Build.X64.tableFillTables
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))

omit [Host] in
/-- The lookup's bytes are its two words'. -/
theorem lut_bytes :
    (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[0 + u]? =
      some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutLo) u)) ∧
    (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[8 + u]? =
      some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutHi) u)) := by decide +kernel

/-- **The product's lookup** (`.LCPI426_0`, region 9) at a cut: its two words, as `eval_mulR` asks. -/
theorem lut_loads (hJ : Start J) (hc : RowCut c) (h9 : c.rs[9]? = some (26, 16))
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (h26 : g 26 = addrOf ".LCPI426_0") :
    (Sym.load 9 0 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutLo ∧
      (Sym.load 9 8 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 ProverAsm.Commit.X64.Standard.lutHi := by
  have hinv := hJ.pre.2.1
  have mt := lut_mem
  have ml : (addrOf ".LCPI426_0", 16) ∈ fillEnvRegions .jump J.y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨(".LCPI426_0", ProverAsm.Statement.Commit.X64.nibbleReduceBytes),
        List.mem_append_left _ (List.mem_append_left _ mt), rfl⟩))
  have hby : BytesAt J.m0.dmem (addrOf ".LCPI426_0") ProverAsm.Statement.Commit.X64.nibbleReduceBytes :=
    (hinv.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ mt))).1
  have hb9 : (c.envAt k g st.data).base 9 = addrOf ".LCPI426_0" := (base_of h9 g st.data).trans h26
  have hld : ∀ o, o ≤ 8 → ∀ w : BitVec 64,
      (∀ u < 8, ProverAsm.Statement.Commit.X64.nibbleReduceBytes[o + u]? = some (Sym.byteOf w u)) →
      (c.envAt k g st.data).load 9 o 8 = w := fun o ho w hw => load8_of_bytes fun u hu => by
    show st.data.dmem.get? _ = _
    rw [hb9, reads_same hJ hc hA (.inl ⟨_, ml, inRange_off _ (by omega)⟩), hby (o + u) (by
      rw [show ProverAsm.Statement.Commit.X64.nibbleReduceBytes.length = 16 from rfl]; omega)]
    have := hw u hu
    rw [List.getElem?_eq_getElem (by
      rw [show ProverAsm.Statement.Commit.X64.nibbleReduceBytes.length = 16 from rfl]; omega)] at this
    exact this
  exact ⟨hld 0 (by omega) _ lut_bytes.1, hld 8 (by omega) _ lut_bytes.2⟩

omit [Host] in
/-- `x86_64::mul` of two words of `K` is their product's word. -/
theorem mul64_kWord (a b : K) :
    ProverAsm.FieldE.mul64 (kWord a) (kWord b) = kWord (a * b) := by
  have h := ProverAsm.FieldE.kOf_mul64 (kWord a) (kWord b)
  rw [show ProverAsm.FieldE.kOf (kWord a) = a from ProverAsm.FieldE.kOf_lane a,
    show ProverAsm.FieldE.kOf (kWord b) = b from ProverAsm.FieldE.kOf_lane b] at h
  rw [← h]
  rfl

omit [Host] in
/-- `kWord` is injective. -/
theorem kWord_inj {a b : K} (h : kWord a = kWord b) : a = b := by
  have := congrArg ProverAsm.FieldE.kOf h
  rwa [show ProverAsm.FieldE.kOf (kWord a) = a from ProverAsm.FieldE.kOf_lane a,
    show ProverAsm.FieldE.kOf (kWord b) = b from ProverAsm.FieldE.kOf_lane b] at this

/-! ## The panic blocks -/

/-- **The `panic_bounds_check` block of the row's checks** (`931`) is a stop call. -/
theorem stop_site (hp : Placed code k) : StopAt shape J k 931 :=
  stopAt hp wS931 fun lf hlf => by
    simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩

/-- **A leaf at the panic of the `pc`'s check** (`931`), RSP 8 into the frame region, refuted by the rows' instructions:
a stop. -/
theorem panic_leaf (hp : Placed code k) (hJ : Start J) (hc : RowCut c) (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hpc : st'.pc = Host.addrOf (k + 931)) (hx : OpsFit J.a.trace J.a.prog → False) :
    Eventually (J.tr shape) J.Stp st' :=
  Block.panic_leaf hJ.stops hJ.pre hJ.s8 hc hA hm hrsp (stop_site hp) hpc hx

/-- **The `Op`'s load's leaf at `panic_fmt`'s block** (`897`, an `Op` that is no `JUMP`), refuted by the rows'
instructions: a stop. -/
theorem stop897 (hp : Placed code k) (hJ : Start J) (hc : RowCut cO) (hA : At2 k J.m0 8 J.Out H0 cO P g st)
    (hm : Match (cO.envAt k g st.data) wO.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 897))
    (hx : OpsFit J.a.trace J.a.prog → False) : Eventually (J.tr shape) J.Stp st' :=
  have hin := cut_in hJ.pre hJ.s8 hc hA
  (panic_walkR (J.lift shape) hp hA.wf wO0_free wP897 hpc hm (hin.rd _ _) (hin.wr _ _)).monoR
    fun st h => hJ.stops.ok.elim (fun h => (hx h).elim) fun hs => hs st ⟨_, by simp [stopEntries], h⟩

omit [Host] in
/-- The row's `pc` is in the program and its instruction a `JUMP`, where the rows' are right. -/
theorem row_op (hf : OpsFit J.a.trace J.a.prog) {j : Nat} (hj : j < J.len) :
    (J.r j).pc < J.a.prog.size ∧ ∃ c d f, J.a.prog.getD (J.r j).pc default = .jump c d f :=
  hf .jump (J.t * runRows + j) (by have := hj; simp only [Job.len, blen] at this; simp only [fillRows]; omega)

/-- **The bound checks of `TABLES`' buffers never fail**, at a cut. -/
theorem no_panic (hJ : Start J) (hc : RowCut c) (hC : Common J g st.data) {e hi : Sym} {x : Nat}
    (he : e.eval (c.envAt k g st.data) = BitVec.ofNat 64 x)
    (hh : hi.eval (c.envAt k g st.data) = BitVec.ofNat 64 (x / 2 ^ 16)) (hx : x < 2 ^ 32) {cs : List (SBool × Bool)}
    (hcs : CondsOk (c.envAt k g st.data) cs) (h : tblStop e hi cs = true) : False :=
  let ⟨h0, h1⟩ := tables_lens (k := k) (st := st) hJ.pre hJ.s8 hc (hC.2.2 22 (by decide)) hC.1.1
  tbl_dead h0 h1 he hh hx hcs h

/-! ## `F64::inv` -/

omit [Host] in
/-- `F64::inv`'s tables are among the fills'. -/
theorem invTables_sub : ∀ t ∈ invTables,
    t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables := fun t ht => by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- `F64::inv`'s contract for the block's steps, with `Sc` bytes of stack. -/
abbrev Inv (J : Job) (Sc : Nat) : Prop := InvTablesSpecR (J.tr shape) (J.Rd shape) (J.Wr shape) Sc

/-- **A call of `F64::inv`** from a cut to the cut `B` after it (no region added, no alias or bound), with `Sc + 8 ≤ S`
bytes of stack (`invStack ≤ Sc`): the facts after it get `Common`'s (`Com`), the buffer of the leaf's state. -/
theorem inv_call {Sc : Nat} (hinv : Inv J Sc) (hSc : Sc + 8 ≤ J.S) (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc)
    (hJ : Start J) {B : Cut2} (hc : RowCut c) (hcB : RowCut B) (hals : B.aliases = []) (hbds : B.bounds = [])
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data)
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call ProverX64V3Clmul.Field.F64Inv.entryLabel B.i)) {b : Bool}
    (hf : shape.frameOk b Sy = true) (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {p : Nat} (hok : callOk2 σ res [] c B p Sy dirtyAll [] [] = true) (hp : B.rs.length ≤ p)
    (h17 : ∀ d, gC σ res [] (c.envAt k g st.data) d 17 = g 17)
    (hP : ∀ st2 : MachineState, InvTablesPost Sc st1.data st2.data → Com shape J st2.data →
      (∀ {bf : Buf 14}, J.BufIs st1.data bf → J.BufIs st2.data bf) →
      P' (gC σ res [] (c.envAt k g st.data) st2.data) st2.data) :
    Eventually (J.tr shape) (fun st2 =>
      At2 k J.m0 8 J.Out H0 B P' (gC σ res [] (c.envAt k g st.data) st2.data) st2) st1 := by
  have hstk : StackOk J.m0 J.S := hJ.pre.2.2.2.2.1
  have h16 : (rspOf J.m0).toNat % 16 = 0 := hJ.pre.2.2.2.2.2.2.2.2.2
  have hiR : ∀ t ∈ invTables, ∀ i < t.2.length, Rd J ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun t ht i hi => .inl ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨t, invTables_sub t ht, rfl⟩)), inRange_off _ hi⟩
  refine stack_call hinv (fun _ _ hq => ⟨hq.1, hq.2.2.1, hq.2.2.2⟩) hSc hJ.pre hc hcB hA hC.com hm hpc hf hrsp rfl
    hok hp (fun hrsp1 hcom1 => ⟨⟨stackOk_below hstk hSc hrsp1 (hA.kept.trans (hm.kept_ro hA.wf)), hiS, ?_,
      tablesAt_below (tablesAt_of_pre hJ.pre invTables_sub (by decide)) hstk.1 hSc hrsp1
        fun t ht j hj => hcom1.2.1.reads hJ.pre hJ.s8 (.inl (hiR t ht j hj).fillReads)⟩,
      stack_in hJ.pre hrsp1 hSc, fun t ht j hj => .inl (.inl (hiR t ht j hj).fillReads)⟩)
    h17 (fun _ q hq => absurd hq (by rw [hals]; exact List.not_mem_nil))
    (fun _ q hq => absurd hq (by rw [hbds]; exact List.not_mem_nil))
    fun st2 hq hcom2 hbuf => hP st2 hq hcom2 fun h => (bufIs_iff hJ).mpr (hbuf ((bufIs_iff hJ).mp h))
  have := hstk.1
  have := hJ.s8
  rw [hrsp1, Fragment.fragBase_toNat (by omega)]
  omega

end

end

end ProverAsm.Layout.FillJob.Jump
