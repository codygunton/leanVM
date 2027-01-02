module

public import ProverAsm.Bus.X64.Balance.Runs.Drawn
import ProverAsm.Bus.X64.Balance.Runs.Keep
import ProverAsm.Bus.X64.Balance.Build.Values
import ProverAsm.Bus.X64.Balance.Runs.GrpStart
import ProverAsm.Bus.X64.LeafFns.Layout.Abort
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Runtime.Mono
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# The first stretch of `leaf::prove_balance` (directives 0 to 776)

`drawn_step`: from the entry (`AtEntry`) to the seventeen drawn challenges (`AtDrawn`), or a refused allocation. `at_drawn` reads the record from the state that `quiet_to776` gives.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay)
open ProverAsm.Statement.TranscriptTier (FsAt)
open ProverAsm.Transcript.X64Tier (LimbsAt)
open ProverAsm.Statement.Whir (VecUsizesAt UsizesAt)
open ProverAsm.Model.Bus.Balance (layout)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits)

set_option linter.unusedSectionVars false

public section

/-! ## The draws -/

theorem run_sampleN : ∀ (n : Nat) (sp : Sponge), transcriptRun (Script.sampleN n) sp = some ((sampledN sp n).1, (sampledN sp n).2, [])
  | 0, _ => rfl
  | n + 1, sp => by
    show transcriptRun (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) sp = _
    rw [transcriptRun_bind]
    show ((transcriptRun ((Script.sampleN n).bind fun xs ↦ .ret ((ProverAsm.Statement.Transcript.sampled sp).1 :: xs)) (ProverAsm.Statement.Transcript.sampled sp).2).map _) = _
    rw [transcriptRun_bind, run_sampleN n]
    rfl

/-- The prover's state after the seventeen draws. -/
@[expose] def drawnState (sp : Sponge) : BusState := ⟨(sampledN sp 16).1, (ProverAsm.Statement.Transcript.sampled (sampledN sp 16).2).1, [], []⟩

theorem run_draws (a : BalanceArgs) (sp : Sponge) : transcriptRun (busAt a.L a.colsA 0) sp = some (drawnState sp, (sampledN sp 17).2, []) := by
  rw [busAt, show 2 ^ busBits = 16 from rfl, transcriptRun_bind, run_sampleN, ProverAsm.Transcript.X64Tier.sampledN_succ sp 16]
  rfl

/-! ## Lists in memory -/

theorem eBytes_flat {d : DataMem} : ∀ (xs : List E) (p : BitVec 64), (∀ j (h : j < xs.length), BytesAt d (off p (24 * j)) xs[j].toBytes) → BytesAt d p (xs.flatMap E.toBytes)
  | [], _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | x :: xs, p, h => fun i hi ↦ by
    have hl : x.toBytes.length = 24 := LayoutTables.E_toBytes_length x
    have hr := eBytes_flat xs (off p 24) fun j hj ↦ by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show off p (24 * (j + 1)) = off (off p 24) (24 * j) by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases h24 : i < 24
    · rw [List.getElem_append_left (by omega)]
      have := h 0 (Nat.succ_pos _) i (by show i < x.toBytes.length; omega)
      rwa [show off p (24 * 0) = p from BitVec.add_zero _] at this
    · rw [List.getElem_append_right (by omega)]
      have := hr (i - 24) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega] at this
      rw [this]
      simp only [hl]

/-- A slice of a list of words. -/
theorem ksAt_slice {d : DataMem} {p : BitVec 64} {xs : List K} (h : KsAt d p xs) {a n : Nat} (han : a + n ≤ xs.length) : KsAt d (off p (8 * a)) ((xs.drop a).take n) := by
  have hln : ((xs.drop a).take n).length = n := by rw [List.length_take, List.length_drop]; omega
  have hlen := length_flatMap K_length
  have hw := h.1
  unfold NoWrap at hw
  refine ⟨?_, fun i hi ↦ ?_⟩
  · unfold NoWrap off
    rw [hln]
    by_cases h0 : n = 0
    · have := (p + BitVec.ofNat 64 (8 * a)).isLt
      omega
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · have hi' : i < 8 * n := by
      have := hlen ((xs.drop a).take n)
      omega
    have e : xs.flatMap K.toBytes = (xs.take a).flatMap K.toBytes ++ (((xs.drop a).take n).flatMap K.toBytes ++ ((xs.drop a).drop n).flatMap K.toBytes) := by
      rw [← List.flatMap_append, ← List.flatMap_append, List.take_append_drop, List.take_append_drop]
    have h1 := hlen (xs.take a)
    rw [List.length_take, Nat.min_eq_left (by omega)] at h1
    have h2 := hlen xs
    have := h.2 (8 * a + i) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this]
    congr 1
    simp only [e]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    congr 1
    omega

/-- Column `i` of the bytecode is its slice of `2^logBytecode` words. -/
theorem pubCol_eq {a : BalanceArgs} (hlen : a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits) {i : Nat} (hi : i < (pubCols a).length) :
    (pubCols a)[i] = (a.L.bytecode.drop (i * 2 ^ a.L.logBytecode)).take (2 ^ a.L.logBytecode) := by
  have hn : a.L.bytecode.length / 2 ^ busBits = 2 ^ a.L.logBytecode := by rw [hlen, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  simp only [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn, List.size_toArray, hn, Array.toList_extract, List.extract_eq_take_drop]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

theorem sideLay_eq (a : BalanceArgs) {l : Nat} (hl : l < 2) : sideLay a l = layout (sideBs a l) := match l, hl with
  | 0, _ => rfl
  | 1, _ => rfl

/-- The offsets of each side are its own layout's; the count side's depth is the push side's. -/
theorem sideLay_offsets (a : BalanceArgs) {l : Nat} (hl : l < 3) : (sideLay a l).offsets = (layout (sideBs a l)).offsets := match l, hl with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-! ## The record -/

section
variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st : MachineState}

theorem word_checks : (∀ l < 3, ∀ j < 4, hasWord cB cB.S 0 (1296 + 32 * l + 8 * j + 8) (.var (42 + 4 * l + j)) = true) ∧ (∀ q < 48, hasWord cB cB.S 8 (8 * q) (.var (80 + q)) = true) ∧
    (∀ t < 3, hasWord cB cB.S 0 (1216 + 8 * t + 8) (.var (128 + t)) = true) ∧ hasWord cB cB.S 0 (600 + 8) (.var 33) = true ∧ hasWord cB cB.S 0 (1104 + 8) (.bin .add .W64 (.var 30) (.lit 8)) = true ∧
    hasWord cB cB.S 0 (1288 + 8) (.ptr 1 0) = true ∧ hasWord cB cB.S 0 (56 + 8) (.var 3) = true ∧ hasWord cB cB.S 0 (208 + 8) (.var 4) = true ∧ hasWord cB cB.S 0 (728 + 8) (.var 78) = true ∧
    hasWord cB cB.S 0 (16 + 8) (.var 9) = true ∧ hasWord cB cB.S 0 (64 + 8) (.lit 576460752303423487) = true := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The bytecode's columns** from the tuples: each is its slice of the bytecode. -/
theorem pub_at (hE : AtEntry c) {d : DataMem} {p : BitVec 64} (hks : KsAt d (BitVec.ofNat 64 (stackArg c.m0 4)) c.a.L.bytecode) (hw : NoWrap p 256)
    (htup : ∀ i < 16, TupleAt d p (BitVec.ofNat 64 (stackArg c.m0 4)) (2 ^ c.a.L.logBytecode) i) : ColsAt d p (pubBufs c) (pubCols c.a) := by
  have hI := hE.call.inputs
  obtain ⟨b0, b8⟩ := hE.call.bytecode
  have hnw := hks.1
  unfold NoWrap at hnw
  refine ⟨by rw [pubCols_length]; exact hw, by rw [pubCols_length]; simp [pubBufs], fun i hi ↦ ?_⟩
  obtain ⟨hi16, hb, hin⟩ := pubCol_within hI.len hi
  have h16 : i < 16 := hi16
  have hpos : 0 < 2 ^ c.a.L.logBytecode := Nat.two_pow_pos _
  have hle : i * 2 ^ c.a.L.logBytecode + 2 ^ c.a.L.logBytecode ≤ c.a.L.bytecode.length := by
    rw [hI.len, show 2 ^ busBits = 16 from rfl, Nat.mul_comm _ 16, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h16
  have hln : ((pubCols c.a)[i]'hi).length = 2 ^ c.a.L.logBytecode := by rw [pubCol_eq hI.len hi, List.length_take, List.length_drop]; omega
  have e : (pubBufs c).getD i 0 = BitVec.ofNat 64 (stackArg c.m0 4) + BitVec.ofNat 64 (8 * 2 ^ c.a.L.logBytecode * i) := by
    rw [hb, off, show 8 * (i * 2 ^ c.a.L.logBytecode) = 8 * 2 ^ c.a.L.logBytecode * i by rw [Nat.mul_assoc, Nat.mul_comm i]]
  have en : ((pubBufs c).getD i 0).toNat = (BitVec.ofNat 64 (stackArg c.m0 4)).toNat + 8 * (i * 2 ^ c.a.L.logBytecode) := by
    rw [hb, off, toNat_add_ofNat _ _ (by omega)]
  obtain ⟨t1, t2⟩ := htup i h16
  rw [← e] at t1
  refine ⟨t1, by rw [hln]; exact t2, fun h ↦ b0 (BitVec.eq_of_toNat_eq ?_), by rw [en]; omega, ?_⟩
  · have h0 : ((pubBufs c).getD i 0).toNat = 0 := by rw [h]; rfl
    have h1 : (BitVec.ofNat 64 (stackArg c.m0 4)).toNat = 0 := by omega
    exact h1
  · rw [hb, pubCol_eq hI.len hi]
    exact ksAt_slice hks hle

/-- **The record of directive 776** from the state that the first part's run reaches. -/
theorem at_drawn (hE : AtEntry c) (hS : fsz ≤ c.S)
    (hA : At2 k c.m0 fsz (Quiet c.σ c.S c.a c.m0) (Hp c.σ c.m0) cB (PSm c.rt c.σ c.m0 c.a (ShQ c.a) (2 ^ c.a.L.logBytecode) 17) g st (rtRel c.σ.own)) :
    ∃ σ', AtDrawn c (fixOf g) (drawnState c.a.ps.sponge) (sampledN c.a.ps.sponge 17).2 σ' c.sc.lines st.data := by
  have H := hE.home
  have hI := hE.call.inputs
  obtain ⟨σ', hP, hfs, hdr⟩ := hA.p
  have body := drawn_body hE hS hA hP
  obtain ⟨hL, hk, hw, hn, -, hq, -⟩ := hP
  obtain ⟨-, hargs, h33, h33a, h27, h40, htup, -, h33l, h33n, hlay⟩ := hL
  have h30 : g 30 = psOf c.m0 := g30_eq hI.toBalanceEntry hargs
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := word_checks
  have wd : ∀ {o j : Nat}, hasWord cB cB.S 0 (o + 8) (.var j) = true → WordAt st.data.dmem (bf c.m0 o) 8 (g j).toNat := fun h ↦ cB_word hA h
  have us : ∀ {o j v : Nat}, hasWord cB cB.S 0 (o + 8) (.var j) = true → (g j).toNat = v → UsizeAt st.data.dmem (bf c.m0 o) v := fun h e ↦ e ▸ ProverAsm.Bus.X64.usizeAt_of_wordAt (wd h) (BitVec.isLt _)
  have hf : ∀ r : Reg64, g r.idx = reg c.m0 r := hA.fixed.regs
  obtain ⟨-, i0, -, i1, -, -, -, -, -, -, -, -⟩ := hI.inputsAt
  have hmu : ∀ l < 2, FW c st.data (1320 + 32 * l) (sideLay c.a l).mu := fun l hl ↦ by
    have := wd (w1 l (by omega) 3 (by decide))
    rw [show 1296 + 32 * l + 8 * 3 = 1320 + 32 * l by omega, show 42 + 4 * l + 3 = 45 + 4 * l by omega, (hlay l (by omega)).2.2.1.1, ← sideLay_eq c.a hl] at this
    exact this
  have g26 : g 26 = BitVec.ofNat 64 (stackArg c.m0 4) := by
    have h := arg_toNat (pre_frame hI.toBalanceEntry).2.2.2.2.1 (k := 3) (by decide)
    rw [← hargs 3 (by decide)] at h
    rw [← h]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have h1 := H.rsp
  have vals : ∀ i < 17, ∀ {p : BitVec 64}, (∀ t < 3, WordAt st.data.dmem (p + BitVec.ofNat 64 (8 * t)) 8 (g (80 + 3 * i + t)).toNat) → BytesAt st.data.dmem p ((sampledN c.a.ps.sponge 17).1.getD i 0).toBytes := fun i hi p hm ↦
    Steps.bytesAt_of_limbsAt (hdr i hi) fun t ht u hu ↦ by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact known_word (hm t ht) hu
  have hgr : (sampledN c.a.ps.sponge 17).2.ground = none := ProverAsm.Transcript.X64Tier.sampledN_ground (.inr (by decide))
  refine ⟨σ', {
    body := body
    sent := ⟨hgr, ?_⟩
    drawn := run_draws _ _
    r12 := hA.m.regs .r12 _ rfl
    r13 := by rw [show reg st.data .r13 = g 40 from hA.m.regs .r13 _ rfl, h40]; rfl
    r14 := by rw [show reg st.data .r14 = g 45 from hA.m.regs .r14 _ rfl, sideLay_eq _ (by decide)]; exact (hlay 0 (by decide)).2.2.1.1
    r15 := (hA.m.regs .r15 _ rfl).trans (hf .rcx)
    rbp := by rw [show reg st.data .rbp = g 8 from hA.m.regs .rbp _ rfl, show g 8 = reg c.m0 .r8 from hf .r8]; exact i1
    words0 := ⟨wd w4, ?_, ?_, fun l hl ↦ ?_, ?_⟩
    wordsP := ⟨?_, ?_, ?_⟩
    count := by have := wd w10; rwa [show g 9 = reg c.m0 .r9 from hf .r9] at this
    limit := cB_word hA w11
    mu := fun l hl ↦ hmu l hl
    w := ⟨⟨?_, ?_⟩, ProverAsm.Transcript.X64Tier.length_sampledN _ _⟩
    beta := ?_ }⟩
  · rw [List.append_nil]
    have hps := hE.call.inputs.ps.1
    have hw := (H.regs _ List.mem_cons_self).1.1
    refine ProverAsm.Transcript.X64Tier.ProverStateAt.keep_fs_rt hps hfs (R := fun q ↦ ¬ (InRegions (psRegs c.m0 c.a) q ∧ ¬ InRange (psOf c.m0) 240 q)) (fun q hq ↦ hk.2.1 q (Classical.not_not.mp hq).1 (Classical.not_not.mp hq).2)
      (fun q hq ↦ ⟨fun h ↦ hq ?_, fun ⟨b, hb, h⟩ ↦ hq ⟨⟨b, List.mem_cons_of_mem _ hb, h⟩, fun h' ↦ H.ps_blocks (Nat.lt_of_lt_of_le h' (by decide)) ⟨b, hb, h⟩⟩⟩) fun b hb ↦ hk.1 b (H.live b hb)
    have hw' : (psOf c.m0).toNat + 288 ≤ 2 ^ 64 := hw
    have e : (psOf c.m0 + BitVec.ofNat 64 240).toNat = (psOf c.m0).toNat + 240 := toNat_add_ofNat _ _ (by omega)
    have h : InRange (psOf c.m0 + BitVec.ofNat 64 240) 48 q := h
    rw [inRange_iff (by omega), e] at h
    refine ⟨⟨_, List.mem_cons_self, ?_⟩, fun h' ↦ ?_⟩
    · show InRange (psOf c.m0) 288 q
      rw [inRange_iff hw']
      omega
    · rw [inRange_iff (by omega)] at h'
      omega
  · have := cB_word hA w5
    rwa [show (Sym.bin .add .W64 (.var 30) (.lit 8)).eval (cB.envAt k g st.data) = off (balancePs c.m0) 8 by
      show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 8) = _
      rw [ProverAsm.Bus.X64.Balance.add_apply, h30]
      rfl] at this
  · have := cB_word hA w6
    have hb : (cB.envAt k g st.data).regions[1]? = some (reg c.m0 .rdi, 120) := by
      show (cB.regions g)[1]? = _
      rw [regions_rsF hA (rest := [(30, 240), (79, 384)]) rfl rfl (by decide)]
      rfl
    rwa [show (Sym.ptr 1 0).eval (cB.envAt k g st.data) = reg c.m0 .rdi by
      show (cB.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb]
      exact BitVec.add_zero _] at this
  · obtain ⟨l0, l2, ⟨-, hz, h8⟩, lu, -⟩ := hlay l hl
    have hnw := side_nw hI hl
    unfold NoWrap at hnw
    have u0 : UsizeAt st.data.dmem (bf c.m0 (1296 + 32 * l)) (sideBs c.a l).length := us (w1 l hl 0 (by decide)) l0
    have u1 : UsizeAt st.data.dmem (off (bf c.m0 (1296 + 32 * l)) 8) (g (43 + 4 * l)).toNat := by
      rw [bf_off]
      exact us (w1 l hl 1 (by decide)) (by rw [show 42 + 4 * l + 1 = 43 + 4 * l by omega])
    have u2 : UsizeAt st.data.dmem (off (bf c.m0 (1296 + 32 * l)) 16) (sideBs c.a l).length := by
      rw [bf_off]
      exact us (w1 l hl 2 (by decide)) (by rw [show 42 + 4 * l + 2 = 44 + 4 * l by omega]; exact l2)
    have hv : VecAt st.data.dmem (bf c.m0 (1296 + 32 * l)) (g (43 + 4 * l)) (sideBs c.a l).length := ⟨_, u0, u1, u2, Nat.le_refl _, by omega, hz, h8⟩
    simp only [sideBlks_eq, sideLay_offsets c.a hl, fixOf]
    exact ⟨⟨hv, u0⟩, by rw [offsets_len]; exact hv, lu⟩
  · exact pub_at hE ((hI.stable _ fun _ hq ↦ body.inputs hE hq).2.2.2.2.2.2.2.2.1) h33n.2.1 fun i hi ↦ by rw [← g26]; exact htup i hi
  · have := wd w7
    rw [show g 3 = reg c.m0 .rdx from hf .rdx, i0] at this
    exact this
  · have := wd w8
    rw [show g 4 = reg c.m0 .rsi from hf .rsi] at this
    exact this
  · have := wd w9
    have h40 := len40 hI (l := 0) (by decide)
    rw [hq.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h40] at this
    exact this
  · rw [show (drawnState c.a.ps.sponge).w.length = 16 from ProverAsm.Transcript.X64Tier.length_sampledN _ _]
    exact hn.2.1
  · refine eBytes_flat _ _ fun j hj ↦ ?_
    have hj : j < 16 := by rwa [show (drawnState c.a.ps.sponge).w.length = 16 from ProverAsm.Transcript.X64Tier.length_sampledN _ _] at hj
    have hb : (cB.regions g)[8]? = some (g 79, 384) := by rw [Cut.regions_get]; rfl
    have := vals j (by omega) (p := off (g 79) (24 * j)) fun t ht ↦ by
      have := leaf_word (A := cB) (g := g) hA.m (w2 (3 * j + t) (by omega)) hb
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 8 * t = 8 * (3 * j + t) by omega, show 80 + 3 * j + t = 80 + (3 * j + t) by omega]
      exact this
    rw [ProverAsm.Transcript.X64Tier.getD_sampledN_succ c.a.ps.sponge hj, List.getD_eq_getElem _ _ (by rw [ProverAsm.Transcript.X64Tier.length_sampledN]; exact hj)] at this
    exact this
  · have := vals 16 (by decide) (p := bf c.m0 1216) fun t ht ↦ by
      have := wd (w3 t ht)
      rw [show bf c.m0 1216 + BitVec.ofNat 64 (8 * t) = bf c.m0 (1216 + 8 * t) from bf_off ..]
      exact this
    rw [ProverAsm.Transcript.X64Tier.getD_sampledN_last c.a.ps.sponge 16] at this
    exact this

/-! ## The stretch -/

theorem malloc_sites : (45, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length ∧ (436, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- **`leaf::layout` returns**, or ends at a refused allocation: from its code and that of its sort. -/
theorem leafLayout_of {S0 Sw offS S : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : S0 + 23488 ≤ S) : LeafLayoutOr AllocAbort c.rt S := by
  obtain ⟨-, -, hcp, -, -, -, hmal, hcal, -, -, hfr, -⟩ := hB.contracts.1
  obtain ⟨_, a0⟩ : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLayout.code k := placed_at hB (d := 0) (i := 62) rfl rfl
  obtain ⟨_, a1⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k := placed_at hB (d := 13) (i := 55) rfl rfl
  obtain ⟨_, a2⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code k := placed_at hB (d := 13) (i := 59) rfl rfl
  obtain ⟨_, a3⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k := placed_at hB (d := 13) (i := 62) rfl rfl
  obtain ⟨_, a4⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code k := placed_at hB (d := 13) (i := 61) rfl rfl
  obtain ⟨_, a5⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code k := placed_at hB (d := 13) (i := 60) rfl rfl
  obtain ⟨_, a6⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k := placed_at hB (d := 13) (i := 56) rfl rfl
  obtain ⟨_, a7⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k := placed_at hB (d := 13) (i := 57) rfl rfl
  obtain ⟨_, a8⟩ : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code k := placed_at hB (d := 13) (i := 58) rfl rfl
  obtain ⟨Sc, e⟩ : ∃ Sc, Sc = S0 + 1280 := ⟨_, rfl⟩
  exact ProverAsm.Bus.X64.LeafLayout.leafLayout_abort a0 a1 a2 a3 a4 a5 a6 a7 a8 hmal hcal hfr (hcp.up (S' := Sc) (by omega)) (by omega) (by omega) (by omega)

/-- **From the entry to the drawn challenges** (directives 0 to 776), or a refused allocation: of the bytecode's columns or of the weights, or inside `leaf::layout`. -/
theorem drawn_step {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 776) ∧ ∃ F s sp σ' lines, AtDrawn c F s sp σ' lines st.data) ∨ BalanceRefused k ⟨c.m0, Kraken.label! proveBalanceLabel⟩ st) ⟨c.m0, Kraken.label! proveBalanceLabel⟩ := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hfz : fsz = 2464 := rfl
  obtain ⟨-, -, -, -, -, -, hmal, -⟩ := hB.contracts.1
  have hlay := leafLayout_of hB (S := S0 + 23488) (Nat.le_refl _)
  obtain ⟨_, hk⟩ := hB.list (ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.entryLabel, ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 12) rfl, List.mem_of_getElem? (i := 2) rfl⟩)
  have hD := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hk
  have hf := leafJob_allocs hB.list
  have e : (⟨c.m0, Host.addrOf (k + c0.i)⟩ : MachineState) = ⟨c.m0, Kraken.label! proveBalanceLabel⟩ := by rw [show Kraken.label! proveBalanceLabel = _ from hp.label (j := 0) rfl]; rfl
  have hDS : ProverAsm.Statement.TranscriptTier.duplexStack + fsz ≤ c.S := Nat.le_trans (by decide : _ ≤ 73728) (by omega)
  have run := quiet_to776 hp (hmal.up (S' := S0 + 23488) (by omega)) hlay hD hE.call.inputs hE.call.pre.2.2.1.2.1 (by omega) hDS
  rw [e] at run
  refine run.mono fun st h ↦ ?_
  rcases h with (⟨i, d, r, hi, h1, h2, h3, h4, h5⟩ | ⟨d, h1, h2, h3, h4⟩) | ⟨g, hA⟩
  · refine .inr ?_
    rcases hi with rfl | rfl
    · exact refused_lib hf malloc_sites.1 rfl h1 h2.pc h2.ret h2.run h2.back h2.rsp h3 h4 (.inl h5)
    · exact refused_lib hf malloc_sites.2 rfl h1 h2.pc h2.ret h2.run h2.back h2.rsp h3 h4 (.inl h5)
  · exact .inr (refused_sub hf layout_callee h1 h2 h3 h4)
  · obtain ⟨σ', h⟩ := at_drawn hE (by omega) hA
    exact .inl ⟨hA.pc, _, _, _, σ', _, h⟩

#guard_axioms drawn_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
