module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltStart
public import ProverAsm.Bus.X64.Balance.Runs.BuiltModel
public import ProverAsm.Bus.X64.Balance.Runs.FilKit
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Runs.FilPush
import ProverAsm.Bus.X64.Balance.Build.Copy
import ProverAsm.Model.Bus.Leaves.Witness
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Whir.X64.PcsOpen.ClaimsLoop
import ProverAsm.Heavy

/-!
# The columns' array in `leaf::prove_balance` (directives 855 to 915)

- `BltLib`: the callees of the blocks' loops. `Glob`: what the cuts from 915 to 1195 have all along: the committed columns and then the bytecode's in one array, the sides' array, the constants of the vector loops. `Glob.keep`: a step keeps it.
- `Blt`: beside that, the `LeafBlock`s so far and the sides' numbers of leaves.
- `cols_len`: the prover commits 210 columns. `cols_app`: two arrays of columns, one after the other.
- `cols_step`: from the sides' array (`Arr`, 855) to the head of side 0 (915), with no block yet, or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees (leafBlockGrowOneLabel)
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Bus.X64.LeafFns (PushTermsAbort)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters (E K)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- **The callees of the blocks' loops**, and where the call is. -/
structure BltLib [Host] (k Sr : Nat) (c : Call) (s0 : MachineState) : Prop where
  entry : AtEntry c
  placed : Placed balanceCode k
  jobs : ∃ calls, leafJobAllocs calls
  malloc : MallocSpec c.rt Sr
  cpy : MemcpySpec c.rt Sr
  push : PushTermsAbort c.rt Sr
  block : GrowOneAbortFor leafBlockGrowOneLabel 88 8 c.rt (Sr + 128)
  stack : Sr + 2592 ≤ c.S

/-- **What the cuts from 915 to 1195 have all along.** `cols` is the array of the columns, `bl` the blocks held beside it. -/
structure Glob [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (cols : BitVec 64) (bl : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  base : ∃ σ', Base c F s sp σ' lines (vb 16 (cols, c.a.cols.length + 16) ++ bl) m
  hdr : VecOf m.dmem (bf c.m0 872) (cols, c.a.cols.length + 16) (c.a.cols.length + 16)
  colsAt : ColsAt m.dmem cols (c.a.colBufs ++ pubBufs c) (c.a.cols ++ pubCols c.a)
  rows : Rows c F s.beta 1888 m
  nPub : FW c m 1096 16
  w63 : ∀ j < 4, FW c m (608 + 8 * j) 63
  w1 : ∀ j < 4, FW c m (672 + 8 * j) 1

/-- **The `LeafBlock`s `bs` are made**, in the buffer `buf`, their terms in the buffers `T`; the sides' numbers of leaves so far are `N`. Beside them the blocks `X` are held. -/
structure Blt [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (cols : BitVec 64) (N : Nat → Nat) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  glob : Glob c F s sp lines cols (lbBlocks buf T bs.length ++ X) m
  blocks : LeafBlocksAt m.dmem (bf c.m0 648) buf T bs
  num : FW c m 16 bs.length
  ptr : FW c m 8 buf.1.toNat
  lens : ∀ i < 3, FW c m (1112 + 8 * i) (N i)

/-- The sides' numbers of leaves where the first `l` sides are done. -/
def lensN (a : BalanceArgs) (s : BusState) (l i : Nat) : Nat := if i < l then lenOf a s i else 1

/-- The ranges `L` are clear of the words of `Glob`. -/
def globClear (L : List (Nat × Nat)) : Bool := baseClear L && clear L 872 24 && clear L 1888 192 && clear L 1096 && clear L 608 32 && clear L 672 32

/-- They are clear of the words of `Blt` too, but the numbers of leaves. -/
def bltClear (L : List (Nat × Nat)) : Bool := globClear L && clear L 648 24 && clear L 16 && clear L 8

end

public section

/-- **The prover commits 210 columns.** -/
theorem cols_len {a : BalanceArgs} (h : HonestBus a.L a.colsA) : a.cols.length = 210 := by
  obtain ⟨prog, input, t, W, h1, -, h3⟩ := h
  have := (ProverAsm.Model.Bus.Leaves.witness_build h1).2
  rw [← h3] at this
  simpa [BalanceArgs.colsA] using this

/-- **Two arrays of columns, one after the other**: the words of the first at `q`, of the second at `r`. -/
theorem cols_app {d : DataMem} {p q r : BitVec 64} {cs cs' : List (BitVec 64)} {cols cols' : List (List K)} (h : ColsAt d q cs cols) (h' : ColsAt d r cs' cols') (hw : NoWrap p (16 * (cols.length + cols'.length))) (m1 : Moved d d q p (16 * cols.length))
    (m2 : Moved d d r (off p (16 * cols.length)) (16 * cols'.length)) : ColsAt d p (cs ++ cs') (cols ++ cols') := by
  refine ⟨by rw [List.length_append]; exact hw, by rw [List.length_append, List.length_append, h.2.1, h'.2.1], fun i hi ↦ ?_⟩
  by_cases hi' : i < cols.length
  · obtain ⟨h1, h2, h3⟩ := h.2.2 i hi'
    rw [List.getD_append _ _ _ _ (by rw [h.2.1]; exact hi'), List.getElem_append_left hi']
    exact ⟨(m1.sub (by omega)).usize h1, (m1.sub (by omega)).usize h2, h3⟩
  · rw [List.length_append] at hi
    obtain ⟨h1, h2, h3⟩ := h'.2.2 (i - cols.length) (by omega)
    rw [List.getD_append_right _ _ _ _ (by rw [h.2.1]; omega), h.2.1, List.getElem_append_right (by omega)]
    have e1 := (m2.sub (o := 16 * (i - cols.length)) (k := 8) (by omega)).usize h1
    have e2 := (m2.sub (o := 16 * (i - cols.length) + 8) (k := 8) (by omega)).usize h2
    rw [off_add, show 16 * cols.length + 16 * (i - cols.length) = 16 * i by omega] at e1
    rw [off_add, show 16 * cols.length + (16 * (i - cols.length) + 8) = 16 * i + 8 by omega] at e2
    exact ⟨e1, e2, h3⟩

section
variable [Kraken.Labels] {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {bl bl' X X' : List (BitVec 64 × Nat)} {m m' : MachineData} {σ'' : RtState} {L : List (Nat × Nat)} {N N' : Nat → Nat} {bs : List LeafBlock}
  {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {beta : E} {o : Nat}

omit [Kraken.Labels] in
/-- A step that leaves the array of the sides. -/
theorem Rows.keep {bs : List (BitVec 64 × Nat)} (h : Rows c F beta o m) (hs : Stay c L bs m m') (hc : clear L o 192 = true) (ho : o + 192 ≤ 2528) : Rows c F beta o m' := fun l hl ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h l hl
  have g : ∀ {o' v : Nat}, FW c m o' v → o ≤ o' → o' + 8 ≤ o + 192 → FW c m' o' v := fun hw h1 h2 ↦ hs.fw hw (clear_sub hc h1 h2) (by omega)
  exact ⟨g h1 (by omega) (by omega), g h2 (by omega) (by omega), g h3 (by omega) (by omega), g h4 (by omega) (by omega), g h5 (by omega) (by omega),
    (hs.eqs (n := 24) (clear_sub hc (by omega) (by omega)) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h6⟩

omit [Kraken.Labels] in
/-- The blocks that each cut of the loops keeps. -/
theorem own0_sub {A : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} : ∀ b ∈ x :: (A ++ (vb 16 (cols, c.a.cols.length + 16))), b ∈ x :: (A ++ (vb 16 (cols, c.a.cols.length + 16) ++ bl)) := fun b hb ↦ by
  rw [← List.append_assoc]
  exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)

/-- **A step keeps `Glob`**, with other blocks beside. -/
theorem Glob.keep (hE : AtEntry c) (h : Glob c F s sp lines cols bl m) (hb : Body c σ'' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ bl')) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ vb 16 (cols, c.a.cols.length + 16))) m m') (hc : globClear L = true) : Glob c F s sp lines cols bl' m' := by
  simp only [globClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  obtain ⟨σ1, hB⟩ := h.base
  have hB' := hB.keep hE hb ⟨hs.fr, hs.own.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)⟩ c1
  have hlen : c.a.colBufs.length = c.a.cols.length := hE.call.inputs.inputsAt.2.2.2.2.2.2.1.2.1
  refine ⟨⟨_, hB'⟩, h.hdr.keep (hs.eqs c2 (by decide)), ?_, h.rows.keep hs c3 (by decide), hs.fw h.nPub c4 (by decide), fun j hj ↦ hs.fw (h.w63 j hj) (clear_sub c5 (by omega) (by omega)) (by omega), fun j hj ↦ hs.fw (h.w1 j hj) (clear_sub c6 (by omega) (by omega)) (by omega)⟩
  refine cols_same hs (hB.body.inputs_same hE hb) (held_vb (b := (cols, c.a.cols.length + 16)) (n := 16) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) ?_) (fun i hi j hj ↦ ?_) h.colsAt
  · rw [List.length_append, pubCols_length]
    exact Nat.le_refl _
  · by_cases hi' : i < c.a.cols.length
    · rw [List.getElem_append_left hi'] at hj
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hi')]
      exact col_inputs hE hi' hj
    · rw [List.getElem_append_right (by omega)] at hj
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      exact pub_inputs hE _ hj

/-- **A step keeps `Blt`**, with other blocks `X'` beside, and the numbers of leaves `N'`. -/
theorem Blt.keepN (hE : AtEntry c) (h : Blt c F s sp lines cols N bs buf T X m) (hb : Body c σ'' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ (lbBlocks buf T bs.length ++ X'))) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ lbBlocks buf T bs.length))) m m') (hc : bltClear L = true) (hN : ∀ i < 3, FW c m' (1112 + 8 * i) (N' i)) :
    Blt c F s sp lines cols N' bs buf T X' m' := by
  simp only [bltClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  exact ⟨h.glob.keep hE hb ⟨hs.fr, hs.own.sub own0_sub⟩ c1, leafBlocks_same h.blocks (hs.eqs c2 (by decide)) hs.own fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hb)), hs.fw h.num c3 (by decide), hs.fw h.ptr c4 (by decide), hN⟩

/-- The same, where the step keeps the numbers of leaves too. -/
theorem Blt.keep (hE : AtEntry c) (h : Blt c F s sp lines cols N bs buf T X m) (hb : Body c σ'' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ (lbBlocks buf T bs.length ++ X'))) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (cols, c.a.cols.length + 16) ++ lbBlocks buf T bs.length))) m m') (hc : (bltClear L && clear L 1112 24) = true) : Blt c F s sp lines cols N bs buf T X' m' := by
  rw [Bool.and_eq_true] at hc
  exact h.keepN hE hb hs hc.1 fun i hi ↦ hs.fw (h.lens i hi) (clear_sub hc.2 (by omega) (by omega)) (by omega)

end

/-- **A region of inputs**, at any state of the body. -/
theorem Body.inp [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {δ : Nat} {r : BitVec 64 × Nat} (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hS : 2456 + δ ≤ c.S) (h0 : 0 < r.2) (hw : NoWrap r.1 r.2)
    (hq : ∀ q, InRange r.1 r.2 q → c.a.inputs q) : RoSeen c σ' own m r := by
  have i := inputs_ro hE h0 hw hq
  exact hb.roSeen hE hS i.1 (List.mem_singleton_self _) h0 i.2

/-- Lanes of literals have one value everywhere. -/
theorem vecOk_lits [Kraken.Labels] {env env' : Env} {ns : List Nat} {n : Nat} {x : BitVec n} (h : VecOk env (ns.map Sym.lit) x) : VecOk env' (ns.map Sym.lit) x := fun j hj ↦ by
  have e : ∀ env : Env, (vlaneAt (ns.map Sym.lit) j).eval env = BitVec.ofNat 64 (ns.getD j 0) := fun env ↦ by
    unfold vlaneAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases ns[j]? <;> simp only [Option.map, Option.getD, Sym.eval]
  rw [e env', h j hj, e env]

theorem mask_mem : (maskLabel, wordsLE [63]) ∈ balanceRodata := by decide
theorem unit_mem : (unitLabel, wordsLE [1]) ∈ balanceRodata := by decide

/-- What the walks and the calls of 870 to 915 write of the frame. -/
@[expose] def csM : List (Nat × Nat) := [(0, 0), (8, 24), (48, 56), (592, 600), (608, 640), (648, 704), (872, 896), (1096, 1104), (1112, 1136)]
/-- The same, from 855 on. -/
@[expose] def csL : List (Nat × Nat) := (240, 248) :: csM

section
variable [Host] {k Sr : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {F : Fix} {s : BusState} {sp : Sponge} {R : MachineState → Prop}

set_option maxHeartbeats 1000000 in
/-- **The columns' array** (855 to 915): the head of side 0 with no block yet, or a refused allocation. -/
theorem cols_step (C : BltLib k Sr c s0) (hA : Arr c F s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 855)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ cols T st2, st2.pc = Host.addrOf (k + 915) → Blt c F s sp lines cols (fun _ ↦ 1) [] (8#64, 0) T [] st2.data → reg st2.data .r9 = BitVec.ofNat 64 192153584101141162 → reg st2.data .r10 = BitVec.ofNat 64 1 → reg st2.data .r11 = BitVec.ofNat 64 0 →
      reg st2.data .r14 = BitVec.ofNat 64 0 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hn := cols_len hE.call.honest
  obtain ⟨n, en⟩ : ∃ n, n = c.a.cols.length := ⟨_, rfl⟩
  have hb := hA.body
  have hcx : reg st.data .rcx = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [hA.rcx, en, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨-, -, -, -, -, -, i2, i3, -⟩ := hE.call.inputs.inputsAt
  -- 855: the size
  have W : Walk k c _ _ _ _ bdD _ _ := walkG (l := "malloc") (by decide +kernel) (i := 855) (ret := 871) (rsN := []) (regs := [(.rcx, .var 19), (.r13, .lit 16), (.rbx, .var 20)]) (words := [Whir.Rec.Kit.fw 64 (.lit 576460752303423487)]) (al := []) (os := []) (vs := [gotAddr "malloc", BitVec.ofNat 64 n, F.cw]) hE C.placed (by omega) hb hpc rfl
    (fun _ h ↦ absurd h List.not_mem_nil) .nil ⟨rv hcx, hA.r13, rv hA.rbx, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wn hA.limit⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have es : sum16.eval (bdD.envAt k (pG c.m0 [gotAddr "malloc", BitVec.ofNat 64 n, F.cw]) st.data) = BitVec.ofNat 64 (n + 16) := by
    simp only [sum16, plus]
    ev
    rw [BitVec.ofNat_add]
  refine W.go bdD_walk hs fun lf st1 hlf hl1 hs1 ↦ ?_
  simp only [bdDLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with hlf | ⟨⟨⟨⟨⟨⟨l1, l2'⟩, l3⟩, -⟩, l4⟩, l5⟩, l6⟩
  · have h0 := has_eval hlf hl1.2.1
    simp only [bigC, SBool.eval, Bool.or_eq_false_iff] at h0
    have := lt_false h0.1
    rw [es, nat64 (by omega)] at this
    simp only [Sym.eval] at this
    exact absurd (show n + 16 < 576460752303423487 by omega) (by simpa using this)
  obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl1 l1 (by decide)
  have e4 := regIs_eval hl1 l4
  have e5 := (regIs_eval hl1 l5).trans es
  have e13 : reg st1.data .r13 = BitVec.ofNat 64 16 := (regIs_eval hl1 l2').trans (by simp only [Sym.eval])
  have w240 := W.word hl1 l6 (by decide) (Nat.zero_le _)
  ev at w240
  have e4 : reg st1.data .rdi = BitVec.ofNat 64 (16 * (n + 16)) := by
    rw [e4]
    simp only [Sym.eval] at es ⊢
    rw [es, shl4]
  refine b1.malloc (i := 870) (n := 16 * (n + 16)) C.jobs C.malloc hE (by omega) p1 p2 built_mallocs.2.1 (by rw [e4, nat64 (by omega)]) (by omega) hs1 fun σ2 st2 q1 b2 t2 r2 s2 g2 ↦ ?_
  refine alloc_test (i := 871) bdE_walk hE C.placed (by omega) b2 g2 q1 s2 hR fun st3 q3 nz al b3 t3 r3 a3 s3 ↦ ?_
  generalize hv : reg st2.data .rax = v at nz al b3 t3 a3
  have u13 : Stay c csM ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a)) st1.data st3.data := Stay.more ⟨t2.fr.mono (by decide), t2.own⟩ t3 (sub_cons [_] _) (by decide)
  have t1 : Stay c csL ((balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a)) st.data st1.data := ⟨t1.fr.mono (by decide), t1.own⟩
  have rk : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbx], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
  -- 873: the committed columns
  have W4 : Walk k c _ _ _ _ bdF _ _ := walkG (l := "memcpy") (by decide +kernel) (i := 873) (ret := 880) (rsN := []) (regs := [(.rax, .var 19)]) (words := [Whir.Rec.Kit.fw 2472 (.var 20), Whir.Rec.Kit.fw 2480 (.var 21)]) (al := []) (os := [])
    (vs := [gotAddr "memcpy", v, BitVec.ofNat 64 (stackArg c.m0 2), BitVec.ofNat 64 n]) hE C.placed (by omega) b3 q3 rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil ⟨rv a3, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn (b3.argW hE (i := 2) (by decide) (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (by rw [en, ← i3]; exact b3.argW hE (i := 3) (by decide) (by decide)))⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W4.go bdF_walk s3 fun lf4 st4 hlf4 hl4 s4 ↦ ?_
  simp only [bdFLf, Bool.and_eq_true] at hlf4
  obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩ := hlf4
  obtain ⟨p1, p2, b4, t4, r4⟩ := W4.calls hl4 l1 (by decide)
  have g2 := (regIs_eval hl4 l2).trans var_eval
  have g3 := (regIs_eval hl4 l3).trans var_eval
  have g4 := regIs_eval hl4 l4
  have g5 := regIs_eval hl4 l5
  have g6 := (regIs_eval hl4 l6).trans var_eval
  ev at g2 g3 g4 g5 g6
  rw [shl4] at g4 g5
  have hv : (v, 16 * (n + 16)) ∈ (v, 16 * (n + 16)) :: (c.a.ps.heap.blocks ++ F.blocks c.a) := List.mem_cons_self
  have hnd := (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup b3.call)).1
  have hlv := ProverAsm.Whir.Open.own_live b3.call hv
  have hne : ∀ b ∈ c.a.ps.heap.blocks ++ F.blocks c.a, b ∈ (v, 16 * (n + 16)) :: (c.a.ps.heap.blocks ++ F.blocks c.a) ∧ b ≠ (v, 16 * (n + 16)) := fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, fun e ↦ hnd (e ▸ hb)⟩
  have hin : ∀ q, InRange (BitVec.ofNat 64 (stackArg c.m0 2)) (16 * n) q → c.a.inputs q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    exact ProverAsm.Bus.X64.Balance.Steps.cols_inputs hE.call.inputs (by rw [← en]; exact hi)
  have hsrc := b4.inp hE (by omega) (r := (BitVec.ofNat 64 (stackArg c.m0 2), 16 * n)) (by simp only; omega) (by rw [en]; exact i2.1) hin
  refine b4.memcpyTo (o := 0) (n := 16 * n) (x := (v, 16 * (n + 16))) C.cpy hE (by omega) p1 hv (hsrc.fit hE b4 (by omega)) (fun q h1 h2 ↦ hsrc.held q h1 ⟨_, hv, by rw [off_zero] at h2; exact Nat.lt_of_lt_of_le h2 (by simp only; omega)⟩) (by rw [off_zero]; exact g2) g3
    (by rw [g4, nat64 (by omega)]) (by omega) (by simp only; omega) rfl s4 fun st5 q5 b5 t5 o5 r5 mv5 s5 ↦ ?_
  have t5 := t5 _ hne
  have u15 := Stay.more (Stay.more u13 t4 (sub_cons [_] _) (by decide)) t5 (fun _ h ↦ h) (by decide)
  -- 880: the bytecode's columns
  have hFp : (F.pub, 256) ∈ c.a.ps.heap.blocks ++ F.blocks c.a := List.mem_append_right _ (List.mem_cons_of_mem _ (by simp [Fix.blocks0]))
  have W6 : Walk k c _ _ _ _ bdG _ _ := walkG (l := "memcpy") (by decide +kernel) (i := 880) (ret := 888) (rsN := []) (regs := [(.r13, .lit 16), (.r14, .var 19), (.rbx, .var 20)]) (words := [Whir.Rec.Kit.fw 600 (.var 21)]) (al := []) (os := [])
    (vs := [gotAddr "memcpy", BitVec.ofNat 64 (16 * n), v, F.pub]) hE C.placed (by omega) b5 (q5.trans p2) rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil
    ⟨(r5 _ rfl).trans ((r4 _ (by simp)).trans ((rk _ (by simp)).trans e13)), rv ((r5 _ rfl).trans g5), rv ((r5 _ rfl).trans g6), trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv ((t1.more u15 (fun _ h ↦ h) (by decide)).fw hA.words0.pub (by decide) (by decide))⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W6.go bdG_walk s5 fun lf6 st6 hlf6 hl6 s6 ↦ ?_
  simp only [bdGLf, Bool.and_eq_true] at hlf6
  obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩ := hlf6
  obtain ⟨p1, p2, b6, t6, r6⟩ := W6.calls hl6 l1 (by decide)
  have h2 := regIs_eval hl6 l2
  have h3 := (regIs_eval hl6 l3).trans var_eval
  have h4 := regIs_eval hl6 l4
  have h5 := (regIs_eval hl6 l5).trans var_eval
  have h6 := regIs_eval hl6 l6
  simp only [plus] at h4
  ev at h2 h3 h4 h5 h6
  have hpn := (hne _ hFp).2
  refine b6.memcpyTo (o := 16 * n) (n := 256) (x := (v, 16 * (n + 16))) (y := (F.pub, 256)) C.cpy hE (by omega) p1 hv (b6.seen_own hE (by omega) (hne _ hFp).1 (by decide) (Nat.le_refl _))
    (fun q h1 h2 ↦ hpn (ProverAsm.Whir.Open.own_eq b6.call (hne _ hFp).1 hv h1 (by
      obtain ⟨i, hi, rfl⟩ := exists_off h2
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by simp only; omega)))) (h4.trans (BitVec.add_comm _ _)) h5 (by rw [h6]; rfl) (by decide) (by simp only; omega) rfl s6 fun st7 q7 b7 t7 o7 r7 mv7 s7 ↦ ?_
  have t7 := t7 _ hne
  have u17 := Stay.more (Stay.more u15 t6 (sub_cons [_] _) (by decide)) t7 (fun _ h ↦ h) (by decide)
  -- 888: the headers and the first constant
  obtain ⟨m1, m2⟩ := b7.con hE (by omega) mask_mem (by decide)
  have m1 := m1.head (n := 8) (by decide) (show 8 ≤ (wordsLE [63]).length by decide)
  have mu := ProverAsm.Whir.X64.PcsOpen.us_of_bytes (ws := [63]) (by decide) m2.1 0 (by decide)
  have W8 : Walk k c _ _ _ _ bdH _ _ := walkC (i := 888) (ret := 0) (rsN := [(18, 8)]) (vs := [addrOf maskLabel, F.w, BitVec.ofNat 64 (n + 16), v]) (regs := [(.r12, .var 19), (.r15, .var 20), (.rbx, .var 21), (.r13, .lit 16)]) (words := [⟨1, 0, 8, .lit 63⟩]) (al := []) (os := []) (ls := [(maskLabel, 1)]) (vr := [])
    hE C.placed (by omega) b7 (q7.trans p2) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact .inr m1.seen) (List.pairwise_singleton _ _)
    ⟨rv ((r7 _ rfl).trans ((r6 _ (by simp)).trans ((r5 _ rfl).trans ((r4 _ (by simp)).trans ((rk _ (by simp)).trans ((r1 _ (by simp)).trans hA.r12)))))), rv ((r7 _ rfl).trans ((r6 _ (by simp)).trans ((r5 _ rfl).trans ((r4 _ (by simp)).trans ((rk _ (by simp)).trans e5))))),
      rv ((r7 _ rfl).trans h3), (r7 _ rfl).trans h2, trivial⟩
    ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), un mu⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide) (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; rfl) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W8.go bdH_walk s7 fun lf8 st8 hlf8 hl8 s8 ↦ ?_
  simp only [bdHLf, atStill, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlf8
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l1'⟩, k13⟩, k9⟩, k10⟩, kv⟩, w592⟩, w872⟩, w880⟩, w888⟩, w648⟩, w656⟩, w664⟩, w1112⟩, w8⟩ := hlf8
  obtain ⟨b8, t8, -⟩ := W8.still hl8 l1' (by decide)
  have u18 := Stay.more u17 t8 (sub_cons [_] _) (by decide)
  have fr8 : ∀ {o : Nat} {x : Sym}, frIs bdH o x lf8 = true → FW c st8.data o (x.eval (bdH.envAt k (pG c.m0 [addrOf maskLabel, F.w, BitVec.ofNat 64 (n + 16), v]) st7.data)).toNat := fun h ↦ W8.word hl8 h (by omega) (Nat.zero_le _)
  have f13 : reg st8.data .r13 = BitVec.ofNat 64 16 := (regIs_eval hl8 k13).trans (by simp only [Sym.eval])
  -- 908: the second constant
  obtain ⟨m1, m2⟩ := b8.con hE (by omega) unit_mem (by decide)
  have m1 := m1.head (n := 8) (by decide) (show 8 ≤ (wordsLE [1]).length by decide)
  have mu := ProverAsm.Whir.X64.PcsOpen.us_of_bytes (ws := [1]) (by decide) m2.1 0 (by decide)
  have W9 : Walk k c _ _ _ _ bdI _ _ := walkC (i := 908) (ret := 0) (rsN := [(18, 8)]) (vs := [addrOf unitLabel]) (regs := [(.r13, .lit 16)]) (words := [⟨1, 0, 8, .lit 1⟩]) (al := []) (os := []) (ls := [(unitLabel, 1)]) (vr := [(.mm0, msk4)])
    hE C.placed (by omega) b8 (at_pc hl8 (beq_iff_eq.mp l1)) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact .inr m1.seen) (List.pairwise_singleton _ _) ⟨f13, trivial⟩
    ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), un mu⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide) (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; rfl)
    (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact vecOk_lits (ns := [63, 63, 63, 63]) (hl8.1.vregs _ _ (beq_iff_eq.mp kv)))
  refine W9.go bdI_walk s8 fun lf9 st9 hlf9 hl9 s9 ↦ ?_
  simp only [bdILf, atStill, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlf9
  obtain ⟨⟨⟨⟨⟨⟨⟨l1, l1'⟩, k11⟩, k14⟩, w608⟩, w672⟩, w16⟩, w1096⟩ := hlf9
  obtain ⟨b9, t9, r9⟩ := W9.still hl9 l1' (by decide)
  have u19 := Stay.more u18 t9 (sub_cons [_] _) (by decide)
  have t19 := t1.more u19 (fun _ h ↦ h) (by decide)
  have fr9 : ∀ {o : Nat} {x : Sym}, frIs bdI o x lf9 = true → FW c st9.data o (x.eval (bdI.envAt k (pG c.m0 [addrOf unitLabel]) st8.data)).toNat := fun h ↦ W9.word hl9 h (by omega) (Nat.zero_le _)
  have up : ∀ {o x : Nat}, FW c st8.data o x → (clear (frOf bdILim) o = true) → o + 8 ≤ 2528 → FW c st9.data o x := fun h h1 h2 ↦ t9.fw h h1 h2
  -- the new block, at the end
  have hv9 : Eqs st7.data.dmem st9.data.dmem v (16 * (n + 16)) := fun i hi ↦ (t9.held (.inr ⟨_, List.mem_cons_of_mem _ hv, rfl, Nat.le_refl _⟩) i hi).trans (t8.held (.inr ⟨_, List.mem_cons_of_mem _ hv, rfl, Nat.le_refl _⟩) i hi)
  have hv5 : Eqs st5.data.dmem st6.data.dmem v (16 * (n + 16)) := t6.held (.inr ⟨_, List.mem_cons_of_mem _ hv, rfl, Nat.le_refl _⟩)
  have hp9 : Eqs st6.data.dmem st9.data.dmem F.pub 256 := ((Stay.more (L := csM) ⟨t7.fr.mono (by decide), t7.own⟩ t8 (sub_cons [_] _) (by decide)).more t9 (sub_cons [_] _) (by decide)).held (.inr ⟨_, List.mem_cons_of_mem _ hFp, rfl, Nat.le_refl _⟩)
  have hI := hE.call.inputs.stable st9.data.dmem fun q hq ↦ b9.inputs hE hq
  have hBl : (c.a.ps.heap.blocks ++ F.blocks c.a ++ (vb 16 (v, c.a.cols.length + 16) ++ (lbBlocks (8#64, 0) (fun _ ↦ (0, 0)) ([] : List LeafBlock).length ++ []))).Perm ((v, 16 * (n + 16)) :: (c.a.ps.heap.blocks ++ F.blocks c.a)) := by
    rw [← en]
    have e1 : vb 16 (v, n + 16) = [(v, 16 * (n + 16))] := vb_pos (Nat.succ_ne_zero _)
    have e2 : lbBlocks (8#64, 0) (fun _ ↦ (0, 0)) ([] : List LeafBlock).length = [] := rfl
    rw [e1, e2, List.append_nil, List.append_nil]
    exact List.perm_append_comm
  have b9' := b9.perm hBl
  have hF0 : ∀ b ∈ F.blocks0 c.a, b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  have hw0 := hA.words0.keep hE hA.body b9 t19 (by decide) hF0
  have hmem : ∀ b ∈ F.blocks c.a, b ∈ (balancePs c.m0, 288) :: (c.a.ps.heap.blocks ++ F.blocks c.a) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  have hW : EsAt st9.data.dmem F.w s.w := (t19.held (.inr ⟨_, hmem (F.w, 384) (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by rw [hA.w.2]⟩)).es hA.w.1
  have hcl : (Decompose.sideW s.w 2).length = 16 := by
    show ProverAsm.Model.Bus.Balance.countWeights.length = 16
    decide +kernel
  have hCw : EsAt st9.data.dmem F.cw (Decompose.sideW s.w 2) := (t19.held (.inr ⟨_, hmem (F.cw, 384) List.mem_cons_self, rfl, by rw [hcl]⟩)).es hA.cw
  have rows := hA.rows.keep t19 (by decide) (by decide)
  have lit : ∀ {o x : Nat} {env : Env}, FW c st9.data o ((Sym.lit x).eval env).toNat → x < 2 ^ 64 → FW c st9.data o x := fun h hx ↦ uwF (by simp only [Sym.eval] at h; exact h) hx
  have lit8 : ∀ {o x : Nat} {env : Env}, FW c st8.data o ((Sym.lit x).eval env).toNat → x < 2 ^ 64 → FW c st8.data o x := fun h hx ↦ uwF (by simp only [Sym.eval] at h; exact h) hx
  have n16 : ∀ {m : MachineData} {o : Nat}, FW c m o ((Sym.var 20).eval (bdH.envAt k (pG c.m0 [addrOf maskLabel, F.w, BitVec.ofNat 64 (n + 16), v]) st7.data)).toNat → FW c m o (n + 16) := fun h ↦ uwF (by rw [var_eval] at h; exact h) (by omega)
  have p21 : ∀ {m : MachineData} {o : Nat}, FW c m o ((Sym.var 21).eval (bdH.envAt k (pG c.m0 [addrOf maskLabel, F.w, BitVec.ofNat 64 (n + 16), v]) st7.data)).toNat → FW c m o v.toNat := fun h ↦ by rw [var_eval] at h; exact h
  have p19 : ∀ {m : MachineData} {o : Nat}, FW c m o ((Sym.var 19).eval (bdH.envAt k (pG c.m0 [addrOf maskLabel, F.w, BitVec.ofNat 64 (n + 16), v]) st7.data)).toNat → FW c m o F.w.toNat := fun h ↦ by rw [var_eval] at h; exact h
  refine cont v (fun _ ↦ (0, 0)) st9 (at_pc hl9 (beq_iff_eq.mp l1)) ⟨⟨⟨σ2, {
    body := b9'
    sent := hA.sent.same (fun b hb ↦ b9.call.own.live b (List.mem_cons_of_mem _ (List.mem_append_left _ hb))) (t19.own.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    drawn := hA.drawn
    words0 := hw0
    wordsP := hA.wordsP.keep t19 (by decide)
    sides := {
      wPtr := up (p19 (fr8 w592)) (by decide) (by decide)
      cwPtr := u19.fw w240 (by decide) (by decide)
      blocks := fun l hl ↦ ⟨(rows l hl).1, (rows l hl).2.1⟩
      layout := fun l hl ↦ ⟨(rows l hl).2.2.1, t19.fw (hA.mu l hl) (by revert l; decide) (by omega)⟩
      weights := fun l hl ↦ ⟨(rows l hl).2.2.2.1, (rows l hl).2.2.2.2.1, ?_⟩
      betas := fun l hl ↦ (rows l hl).2.2.2.2.2 } }⟩, ?_, ?_, hA.rows'.keep t19 (by decide) (by decide), lit (fr9 w1096) (by decide), fun j hj ↦ lit (fr9 (w608 j hj)) (by decide), fun j hj ↦ lit (fr9 (w672 j hj)) (by decide)⟩, ?_, lit (fr9 w16) (by decide), ?_, fun i hi ↦ ?_⟩
    ((r9 _ (by simp)).trans ((regIs_eval hl8 k9).trans (by simp only [Sym.eval]))) ((r9 _ (by simp)).trans ((regIs_eval hl8 k10).trans (by simp only [Sym.eval]))) ((regIs_eval hl9 k11).trans (by simp only [Sym.eval])) ((regIs_eval hl9 k14).trans (by simp only [Sym.eval])) s9
  · obtain hl2 | rfl : l < 2 ∨ l = 2 := by omega
    · rw [Fix.sideW, ite_eq_right (by omega), Decompose.sideW, ite_eq_right (by omega)]
      exact ⟨hW, hA.w.2⟩
    · exact ⟨hCw, hcl⟩
  · rw [← en]
    exact vecOf_words (up (n16 (fr8 w872)) (by decide) (by decide)) (up (p21 (fr8 w880)) (by decide) (by decide)) (up (n16 (fr8 w888)) (by decide) (by decide)) (Nat.le_refl _) (by simp only; omega) ⟨nz, al⟩
  · refine cols_app hI.2.2.2.2.2.2.1 hw0.pubAt ?_ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · rw [pubCols_length, ← en]
      exact hlv.2.1
    · rw [← en] at hi
      have h1 := hv9 i (by omega)
      have h2 := o7 i (by simp only; omega) (.inl hi)
      have h3 := hv5 i (by omega)
      have h4 := mv5 i hi
      rw [off_zero] at h4
      have h5 := b4.inputs_same hE b9 _ (hin _ (inRange_lt' hi))
      exact h1.trans (h2.trans (h3.trans (h4.trans h5.symm)))
    · rw [pubCols_length, show 16 * 2 ^ LeanVM.Protocol.Verifier.busBits = 256 from rfl] at hi
      rw [← en]
      have h1 := hv9 (16 * n + i) (by omega)
      have h2 := mv7 i hi
      have h3 := hp9 i hi
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
      exact h1.trans (h2.trans h3.symm)
  · refine ⟨vecOf_words (up (lit8 (fr8 w648) (by decide)) (by decide) (by decide)) (up (lit8 (fr8 w656) (by decide)) (by decide) (by decide)) (up (lit8 (fr8 w664) (by decide)) (by decide) (by decide)) (Nat.le_refl _) (by decide) ⟨by decide, by decide⟩, by unfold NoWrap; decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · exact up (lit8 (fr8 w8) (by decide)) (by decide) (by decide)
  · exact up (lit8 (fr8 (w1112 i hi)) (by decide)) (by revert i; decide) (by omega)

end

#guard_axioms cols_len
#guard_axioms cols_step

end

end ProverAsm.Bus.X64.Balance.CutState
