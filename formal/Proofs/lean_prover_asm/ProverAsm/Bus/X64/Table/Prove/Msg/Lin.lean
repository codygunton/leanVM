module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Turn
public import ProverAsm.Bus.X64.Table.Jobs.Basic
public import ProverAsm.Bus.X64.BodyKit.Libc
import ProverAsm.Bus.X64.Table.Prove.Msg.Splat
import ProverAsm.Bus.X64.Table.Prove.Msg.LinWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.LinWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round: the linear part's coefficients in eight lanes (1444 to 1521)

- `Ex`: what the code keeps in the frame from here to the message: the loop's registers, the round's coordinate, the columns' slice, the weights.
- `lin`: the buffer is allocated, unless the part is empty, and filled; or the allocation was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverX64V3Clmul.Field.Powers (xr eval_xr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- **While table `i`'s state is built**: what `Fresh` has, in the frame but for R12 and R14; the thread holds the blocks `xb` besides. -/
structure Ex [Host] (c : TCall) (r i : Nat) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  turn : Turn c r i xb (tabsAt c.a r i d) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m
  tau : (tab d i).tau = varAt c.a r + 1
  none : (tab d i).nextMessage = none ∧ (tab d i).state = none
  saved : Saved c r i d m
  coord : FW c m 2480 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c0.toNat ∧ FW c m 2488 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧ FW c m 1120 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧
    FW c m 1312 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c2.toNat
  cols : FW c m 352 (c.a.bufs.getD i default).slice.toNat ∧ FW c m 96 (tab d i).cols.length
  half : FW c m 1008 (2 ^ varAt c.a r)
  weights : FW c m 1024 P.eqr.1.toNat ∧ FW c m 896 d.eqr.size
  limit : FW c m 32 9223372036854775744
  r14 : reg m .r14 = recOf P (i + 1)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)

/-- The words of `Ex` besides those of `Turn` and `Saved`. -/
def exWords : List Nat := [2480, 2488, 1120, 1312, 352, 96, 1008, 1024, 896, 32]

/-- The block of a buffer of `n` bytes, if there is one. -/
def someBlock (q : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := if n = 0 then [] else [(q, n)]

/-- **The linear part is there** (1521): its terms with their coefficients in eight lanes, in the buffer at RAX, of the capacity in RCX. -/
structure LinDone [Host] (c : TCall) (r i : Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  ex : Ex c r i (someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv m
  rbx : reg m .rbx = recOf P i
  r13 : reg m .r13 = recOf P i
  rax : reg m .rax = q
  len : reg m .rcx = BitVec.ofNat 64 (tab d i).form.lin.length ∧ reg m .r9 = BitVec.ofNat 64 (tab d i).form.lin.length
  align : q.toNat % 64 = 0
  terms : SplatsAt m.dmem q (tab d i).form.lin

/-- **The buffer is there** (1501), its terms not yet. -/
structure LinBuf [Host] (c : TCall) (r i : Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  ex : Ex c r i (someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv m
  rbx : reg m .rbx = recOf P i
  r13 : reg m .r13 = recOf P i
  rax : reg m .rax = q
  len : reg m .rcx = BitVec.ofNat 64 (tab d i).form.lin.length ∧ reg m .r9 = BitVec.ofNat 64 (tab d i).form.lin.length
  align : q.toNat % 64 = 0
  r15 : reg m .r15 = (bufOf P i).lin.1

end

public section

section
variable [Host] {c : TCall} {k r i : Nat} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData}
  {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- **`Ex` across a step** that leaves its words, R12 and R14. -/
theorem Ex.stay (he : Entry c) (H : HomeC c) (h : Ex c r i xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ xb' ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12)
    (hc : (turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L exWords) = true := by decide) : Ex c r i xb' σ'' lines' P d sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have w := fun {o v : Nat} (ho : o ∈ exWords) (hw : FW c m o v) ↦ s.word c4 ho hw
  exact ⟨h.turn.stay he H s hk hb c1 c2, h.tau, h.none, h.saved.stay s c3, ⟨w (by decide) h.coord.1, w (by decide) h.coord.2.1, w (by decide) h.coord.2.2.1, w (by decide) h.coord.2.2.2⟩,
    ⟨w (by decide) h.cols.1, w (by decide) h.cols.2⟩, w (by decide) h.half, ⟨w (by decide) h.weights.1, w (by decide) h.weights.2⟩, w (by decide) h.limit, h14.trans h.r14, h12.trans h.r12⟩

omit [Host] in
/-- The bytes of `n` terms in eight lanes, as the code computes them. -/
theorem bytes256 {n : Nat} : BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (256 * n) := by
  rw [shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Host] in
theorem memalign_site : ((callsIn tableCode 0 tableCode.length).contains (1482, some "posix_memalign@GOTPCREL")) = true := by set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
/-- The test that the size of `n` terms in eight lanes is one of an allocation. -/
theorem size_test {n : Nat} (hn : n < 2 ^ 51) : CmpOp.eq.apply .W8 (BinOp.or.apply .W8
    (BinOp.merge.apply .W8 (BitVec.ofNat 64 9223372036854775744) (if (!CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744) &&
      !CmpOp.eq.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.merge.apply .W8 (BinOp.shr.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 56)) (if (!CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 56)) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
  have a : CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744) = true := by
    rw [bytes256, ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true_eq]
    omega
  have b : BinOp.shr.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 56) = 0#64 := by
    rw [shr64 _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  simp only [a, b, Bool.not_true, Bool.false_and]
  decide

omit [Host] in
theorem zero32 (x : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  have h : NativeRustcX64.Sym.low .W32 (BinOp.and.apply .W32 x x) = x.setWidth 32 := by
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& BitVec.setWidth 32 x)) = _
    rw [BitVec.and_self]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  show (NativeRustcX64.Sym.low .W32 (BinOp.and.apply .W32 x x) == NativeRustcX64.Sym.low .W32 (BitVec.ofNat 64 0)) = _
  rw [h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- **A linear part is short**: its buffer is a held block. -/
theorem Turn.lin_small (H : HomeC c) {ts : List Table} {w q : E} (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) : (ts.getD i default).form.lin.length ≤ (bufOf P i).lin.2 ∧ (ts.getD i default).form.lin.length < 2 ^ 51 ∧
    (0 < (ts.getD i default).form.lin.length → ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2) ∈ (bufOf P i).blocks) := by
  have hT := h.table.1
  have hle := hT.form.lin.1.le
  have hm : 0 < (ts.getD i default).form.lin.length → ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2) ∈ (bufOf P i).blocks := fun h0 ↦
    List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ (.head _)), by simp only [decide_eq_true_eq]; omega⟩
  refine ⟨hle, ?_, hm⟩
  by_cases h0 : 0 < (ts.getD i default).form.lin.length
  · have := (own_live (h.keptC H) (bufs_mem (c := c) (xb := xb) (pv := pv) (h.table.2.symm ▸ h.lt) (hm h0))).2.2.2.1
    simp only at this
    omega
  · omega

/-- **The buffer of the linear part.** -/
theorem lin_alloc {Sr : Nat} (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1444 (Fresh c r i σ' lines P d sp bytes pv) (At k 1501 fun m ↦ ∃ σ'' q, LinBuf c r i q σ'' lines P d sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  obtain ⟨b1, b2, b3⟩ := h0.lin_small H
  have hT := h0.table.1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  rw [eT] at b1 b2 b3 hT
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  let n := (tab d i).form.lin.length
  let z := ProverAsm.Mle.F192.ofE (c.a.zeta.getD (varAt c.a r) 0)
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), recOf P (i + 1), BitVec.ofNat 64 (2 ^ varAt c.a r), (c.a.bufs.getD i default).slice, BitVec.ofNat 64 (tab d i).cols.length, (bufOf P i).lin.1, BitVec.ofNat 64 n,
    gotAddr "posix_memalign", 0, 0, 0, z.c0, z.c1, z.c2, P.eqr.1, BitVec.ofNat 64 d.eqr.size] ++ sumGh c r i d ++ uppers m .mm0 ++ uppers m .mm1 ++ uppers m .mm2
  have hrs : freshT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (gotAddr "posix_memalign", 8)] := rfl
  obtain ⟨⟨cap, v1, v2, v3, -⟩, -⟩ := hT.form.lin.1
  have rec8 := fun {o v : Nat} (hw : UsizeAt m.dmem (off (recOf P i) o) v) ↦ ByteWord.ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt hw)
  have v2' : UsizeAt m.dmem (off (recOf P i) 64) (bufOf P i).lin.1.toNat := by rwa [off_off] at v2
  have v3' : UsizeAt m.dmem (off (recOf P i) 72) n := by rwa [off_off] at v3
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have hh := he.half_lt r
  -- The state at 1501, once the buffer is there.
  have mk : ∀ (st' : MachineData) (L : List (Nat × Nat)) (σ2 : RtState) (q : BitVec 64), Stay c L (P.blocks c.a.n ++ [] ++ pv.block 1) m st' → KeptC c (depth c.m0) σ2 lines (P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) st' →
      (turnClear L && clearAll L [1664, 1672]) = true → q.toNat % 64 = 0 →
      (Saved c r i d st' ∧ (FW c st' 2480 z.c0.toNat ∧ FW c st' 2488 z.c1.toNat ∧ FW c st' 1120 z.c1.toNat ∧ FW c st' 1312 z.c2.toNat) ∧ (FW c st' 352 (c.a.bufs.getD i default).slice.toNat ∧ FW c st' 96 (tab d i).cols.length) ∧
        FW c st' 1008 (2 ^ varAt c.a r) ∧ (FW c st' 1024 P.eqr.1.toNat ∧ FW c st' 896 d.eqr.size) ∧ FW c st' 32 9223372036854775744) →
      (reg st' .rbx = recOf P i ∧ reg st' .r13 = recOf P i ∧ reg st' .r14 = recOf P (i + 1) ∧ reg st' .r12 = off P.tables (tableBytes * 6) ∧ reg st' .r15 = (bufOf P i).lin.1) →
      (reg st' .rax = q ∧ reg st' .rcx = BitVec.ofNat 64 n ∧ reg st' .r9 = BitVec.ofNat 64 n) → LinBuf c r i q σ2 lines P d sp bytes pv st' := by
    intro st' L σ2 q s k' hc hq ⟨a1, a2, a3, a4, a5, a6⟩ ⟨r1, r2, r3, r4, r5⟩ ⟨u1, u2, u3⟩
    simp only [Bool.and_eq_true] at hc
    have ht := h0.stay (xb' := someBlock q (256 * n)) he H s k' (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)) hc.1 hc.2
    exact ⟨⟨ht, h.tau, h.none, a1, a2, a3, a4, a5, a6, r3, r4⟩, r1, r2, u1, ⟨u2, u3⟩, hq, r5⟩
  let L1 : List (Nat × Nat) := [(1312, 1320), (1120, 1128), (352, 360), (96, 104), (1008, 1016), (32, 40), (1024, 1032), (896, 904), (2480, 2496), (224, 232), (384, 400), (480, 496), (320, 328), (704, 712), (160, 168)]
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wFresh hrs ⟨(h0.rec_seen H).1, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨h.r14, h.r12, h.rbx.trans (add_ofInt_zero _).symm, h.r13.trans (add_ofInt_zero _).symm, h.weights.1, h.weights.2, h.zeta.2.1, h.zeta.2.2, h.r15, trivial⟩
    ⟨frame_in H hrs (.ofNat h0.words.half), .of (ProverAsm.Bus.X64.wordAt_of_usizeAt hT.cols.1) rfl, rec8 hT.cols.2, .of (ProverAsm.Bus.X64.wordAt_of_usizeAt v2') rfl, rec8 v3', ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm0, eight (.var 39) (.var 40) 41), (.mm1, eight (.var 37) (.var 38) 47), (.mm2, eight (.var 31) (.var 32) 53)]) (P := fun p : RegMm × List Sym ↦ VecOk (freshT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1))
      ⟨vec_two h.highs rfl, vec_two h.endpoint rfl, vec_two h.zeta.1 rfl, trivial⟩ hp) (bs := [(384, 16), (480, 16), (2480, 16)]) rfl (by decide) ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, L1, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [z0]
    exact got_label hk hsm
  -- The size is one of an allocation.
  · exact absurd ((congrArg (!·) (size_test b2)).symm.trans hl1.2.1.1) (by decide)
  all_goals
    have tw := fun {o v} (hx : hasWord freshT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
    have tn := fun {o a v} (hx : hasWord freshT _ 0 (o + 8) v = true) (hv : v.eval _ = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) ↦ (by have := tw hx; rwa [hv, ofNat_word ha] at this : FW c st1.data o a)
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have hcl : (tab d i).cols.length < 2 ^ 64 := hT.cols.2.1
    have hsz : d.eqr.size < 2 ^ 64 := by rw [← h0.eqr.1.2]; exact wordOf_lt_pow _ _ 8
    have hsv : Saved c r i d st1.data := ⟨tw (o := 224) (v := .var 36) (by decide +kernel), ⟨tw (o := 384) (v := .var 37) (by decide +kernel), by rw [g8]; exact tw (o := 392) (v := .var 38) (by decide +kernel)⟩,
      tw (o := 480) (v := .var 39) (by decide +kernel), tw (o := 488) (v := .var 40) (by decide +kernel)⟩
    have hco : FW c st1.data 2480 z.c0.toNat ∧ FW c st1.data 2488 z.c1.toNat ∧ FW c st1.data 1120 z.c1.toNat ∧ FW c st1.data 1312 z.c2.toNat :=
      ⟨tw (o := 2480) (v := .var 31) (by decide +kernel), tw (o := 2488) (v := .var 32) (by decide +kernel), tw (o := 1120) (v := .var 32) (by decide +kernel), tw (o := 1312) (v := .var 33) (by decide +kernel)⟩
    have hcs : FW c st1.data 352 (c.a.bufs.getD i default).slice.toNat ∧ FW c st1.data 96 (tab d i).cols.length := ⟨tw (o := 352) (v := .var 23) (by decide +kernel), tn (o := 96) (v := .var 24) (by decide +kernel) rfl hcl⟩
    have hhf : FW c st1.data 1008 (2 ^ varAt c.a r) := tn (o := 1008) (v := .var 22) (by decide +kernel) rfl (by omega)
    have hwt : FW c st1.data 1024 P.eqr.1.toNat ∧ FW c st1.data 896 d.eqr.size := ⟨tw (o := 1024) (v := .var 34) (by decide +kernel), tn (o := 896) (v := .var 35) (by decide +kernel) rfl hsz⟩
    have hlm : FW c st1.data 32 9223372036854775744 := tn (o := 32) (v := .lit 9223372036854775744) (by decide +kernel) rfl (by decide)
    have hrg : reg st1.data .rbx = recOf P i ∧ reg st1.data .r13 = recOf P i ∧ reg st1.data .r14 = recOf P (i + 1) ∧ reg st1.data .r12 = off P.tables (tableBytes * 6) ∧ reg st1.data .r15 = (bufOf P i).lin.1 :=
      ⟨(rg (q := .rbx) (v := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), (rg (q := .r13) (v := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), rg (q := .r14) (v := .var 21) (by decide +kernel),
        rg (q := .r12) (v := .var 20) (by decide +kernel), rg (q := .r15) (v := .var 25) (by decide +kernel)⟩
    have ec := hl1.2.1.1
  -- No linear term.
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, bytes256, decide_eq_true_eq] at ec
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat ec
      rw [ofNat_word (show 256 * n < 2 ^ 64 by omega)] at this
      have : 256 * n = 0 := this
      omega
    have e0 : someBlock 64#64 (256 * n) = [] := by rw [hn0]; rfl
    exact .done _ (.inl ⟨hl1.2.2, σ', 64#64, mk _ _ _ _ s1 (by rw [e0]; exact k1) (by decide) (by decide) ⟨hsv, hco, hcs, hhf, hwt, hlm⟩ hrg
      ⟨rg (q := .rax) (v := .lit 64) (by decide +kernel), (rg (q := .rcx) (v := .lit 0) (by decide +kernel)).trans (by rw [hn0]; rfl), rg (q := .r9) (v := .var 26) (by decide +kernel)⟩⟩)
  -- The buffer.
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 0) = false at ec
  rw [zero64, bytes256, decide_eq_false_iff_not] at ec
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e ↦ ec (by rw [e]; rfl)
  have hdx : (reg st1.data .rdx).toNat = 256 * n := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := .bin .shl .W64 (.var 26) (.lit 8)) (by decide +kernel)]
    exact (congrArg BitVec.toNat bytes256).trans (ofNat_word (by omega))
  have w320 : FW c st1.data 320 n := tn (o := 320) (v := .var 26) (by decide +kernel) rfl (by omega)
  have w160 : FW c st1.data 160 (256 * n) := tn (o := 160) (v := .bin .shl .W64 (.var 26) (.lit 8)) (by decide +kernel) bytes256 (by omega)
  have w704 : FW c st1.data 704 0 := tn (o := 704) (v := .lit 0) (by decide +kernel) rfl (by decide)
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (v : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → reg st2.data .rbp = rspOf c.m0 - 8#64 → st2.pc = Host.addrOf (k + 1483) →
      FW c st2.data 704 v.toNat → FW c st2.data 320 n → FW c st2.data 160 (256 * n) → ((reg st2.data .rax).setWidth 32 = 0 → v ≠ 0) → Reaches ⟨m, Host.addrOf (k + 1444)⟩ st2 →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses ∧ ∀ st3, RefusedExit st3 → Reaches st2 st3 → TableRefused k ⟨m, Host.addrOf (k + 1444)⟩ st3) →
      ((reg st2.data .rax).setWidth 32 = 0 → ∀ st3, KeptC c (depth c.m0) σ2 lines own2 st3.data → Stay c [] own2 st2.data st3.data → st3.pc = Host.addrOf (k + 1501) → reg st3.data .rax = v → reg st3.data .rcx = BitVec.ofNat 64 n →
        reg st3.data .r9 = BitVec.ofNat 64 n → (∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st3.data q = reg st2.data q) → At k 1501 (fun m ↦ ∃ σ'' q, LinBuf c r i q σ'' lines P d sp bytes pv m) st3) →
      Eventually (step1 Host.exe) (fun st ↦ At k 1501 (fun m ↦ ∃ σ'' q, LinBuf c r i q σ'' lines P d sp bytes pv m) st ∨ TableRefused k ⟨m, Host.addrOf (k + 1444)⟩ st) st2 := by
    intro st2 σ2 own2 v k2 hbp hpc x1 x2 x3 hv r2 bad good
    let vs2 : List (BitVec 64) := [0, 0, 0, reg st2.data .rax, v, BitVec.ofNat 64 (256 * n), 0, BitVec.ofNat 64 n]
    have hrs2 : linBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    refine table_walk H k2 hbp hp wLinBack hrs2 trivial trivial hpc rfl ⟨rfl, trivial⟩ ⟨frame_in H hrs2 (.of x1 rfl), frame_in H hrs2 (.ofNat x2), frame_in H hrs2 (.ofNat x3), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _) ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
        ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr ((bad e).2 st3 (refused_raw hl3.2.2.1 ?_ (bad e).1) r3))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 64 from tmpl_reg hl3 (show wLinBack.S0.reg .rdi = some (.lit 64) by decide +kernel)]
      decide
    · have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 v v) (BitVec.ofNat 64 0) = true at e'
      rw [zero64, decide_eq_true_eq] at e'
      exact absurd e' (hv e)
    · have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      refine .done _ (.inl (good e st3 k3 s3 hl3.2.2 (tmpl_reg hl3 (v := .var 23) (by decide +kernel)) (tmpl_reg hl3 (v := .var 26) (by decide +kernel)) (tmpl_reg hl3 (v := .var 26) (by decide +kernel)) fun q hq ↦ ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact tmpl_reg hl3 (v := .reg .rbx) (by decide +kernel)
      · exact tmpl_reg hl3 (v := .reg .r12) (by decide +kernel)
      · exact tmpl_reg hl3 (v := .reg .r13) (by decide +kernel)
      · exact tmpl_reg hl3 (v := .reg .r14) (by decide +kernel)
      · exact tmpl_reg hl3 (v := .reg .r15) (by decide +kernel)
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h0.body.rbp
  refine memalign_step (n := 256 * n) (o := 704) (k := 6) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 712) (by decide +kernel)).trans (frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1444)⟩) H hrs 704)) (show 704 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 64) (by decide +kernel)]; rfl) (by decide) hdx (by omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 q hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] (P.blocks c.a.n ++ [] ++ pv.block 1) st1.data st2.data := .after a2
    exact back st2 σ2 _ 0 k2 (s2.rbp.trans hbp1) (a2.pc.trans hl1.2.2.2) (s2.word (os := [704]) (by decide) (by decide) w704) (s2.word (os := [320]) (by decide) (by decide) w320) (s2.word (os := [160]) (by decide) (by decide) w160)
      (fun e ↦ absurd e hx) a2.reach (fun _ ↦ ⟨hno, fun st3 hr hx3 ↦ refused_of memalign_site rfl hr (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) hx st3 hx3)⟩) fun e ↦ absurd e hx
  · have s2 : Stay c [(704, 712)] (P.blocks c.a.n ++ [] ++ pv.block 1) st1.data st2.data := .after a2
    have hq0 : q ≠ 0 := (own_live k2 (.head _)).2.2.1
    refine back st2 σ2 _ q k2 (s2.rbp.trans hbp1) (a2.pc.trans hl1.2.2.2) hw (s2.word (os := [320]) (by decide) (by decide) w320) (s2.word (os := [160]) (by decide) (by decide) w160) (fun _ ↦ hq0) a2.reach (fun e ↦ absurd hx e)
      fun _ st3 k3 s3 hpc3 x1 x2 x3 rr ↦ ⟨hpc3, σ2, q, ?_⟩
    have s23 := s2.trans (s3.sub (bs' := P.blocks c.a.n ++ [] ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
    have eb : someBlock q (256 * n) = [(q, 256 * n)] := ite_eq_right (by omega)
    have w := fun {o v : Nat} (ho : o ∈ exWords) (hw : FW c st1.data o v) ↦ s23.word (os := exWords) (by decide) ho hw
    have hr5 := fun q (hq : q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15]) (hc : calleeSaved q = true) ↦ (rr q hq).trans (a2.regs q hc)
    refine mk st3.data _ σ2 q (s1.trans s23 fun _ h ↦ h) (k3.perm ?_) (by decide) hal ⟨hsv.stay s23, ⟨w (by decide) hco.1, w (by decide) hco.2.1, w (by decide) hco.2.2.1, w (by decide) hco.2.2.2⟩, ⟨w (by decide) hcs.1, w (by decide) hcs.2⟩,
      w (by decide) hhf, ⟨w (by decide) hwt.1, w (by decide) hwt.2⟩, w (by decide) hlm⟩ ⟨(hr5 .rbx (by simp) rfl).trans hrg.1, (hr5 .r13 (by simp) rfl).trans hrg.2.1, (hr5 .r14 (by simp) rfl).trans hrg.2.2.1,
        (hr5 .r12 (by simp) rfl).trans hrg.2.2.2.1, (hr5 .r15 (by simp) rfl).trans hrg.2.2.2.2⟩ ⟨x1, x2, x3⟩
    rw [eb, List.append_nil, List.append_assoc]
    exact List.perm_middle

/-- **The linear part's terms are copied.** -/
theorem lin_fill {q : BitVec 64} (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1501 (LinBuf c r i q σ' lines P d sp bytes pv) (At k 1521 (LinDone c r i q σ' lines P d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.ex.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  obtain ⟨b1, b2, b3⟩ := h0.lin_small H
  have hT := h0.table.1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  rw [eT] at b1 b2 b3 hT
  let n := (tab d i).form.lin.length
  let bs := P.blocks c.a.n ++ pv.block 1
  have hsub : ∀ b ∈ bs, b ∈ P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  let vs : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 n]
  have hrs : linBufT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wLinBuf hrs trivial trivial rfl rfl ⟨h.len.2, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have ec := hl1.2.1.1
    have e14 : reg st1.data .r14 = reg m .r14 := rg (v := .reg .r14) (by decide +kernel)
    have e12 : reg st1.data .r12 = reg m .r12 := rg (v := .reg .r12) (by decide +kernel)
    have ebx : reg st1.data .rbx = reg m .rbx := rg (v := .reg .rbx) (by decide +kernel)
    have e13 : reg st1.data .r13 = reg m .r13 := rg (v := .reg .r13) (by decide +kernel)
    have eax : reg st1.data .rax = reg m .rax := rg (v := .reg .rax) (by decide +kernel)
    have ecx : reg st1.data .rcx = reg m .rcx := rg (v := .reg .rcx) (by decide +kernel)
    have e9 : reg st1.data .r9 = BitVec.ofNat 64 n := rg (v := .var 26) (by decide +kernel)
    have hE := h.ex.stay he H s1 k1 hsub e14 e12
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, decide_eq_true_eq] at ec
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat ec
      rwa [ofNat_word (show n < 2 ^ 64 by omega)] at this
    exact .done _ (.inl ⟨hl1.2.2, hE, ebx.trans h.rbx, e13.trans h.r13, eax.trans h.rax, ⟨ecx.trans h.len.1, e9⟩, h.align, fun u hu ↦ absurd hu (by show ¬ u < n; omega)⟩)
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = false at ec
  rw [zero64, decide_eq_false_iff_not] at ec
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e ↦ ec (by rw [e]; rfl)
  have eb : someBlock q (256 * n) = [(q, 256 * n)] := ite_eq_right (by omega)
  have hq : (q, 256 * n) ∈ P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (by rw [eb]; exact .head _))
  have hnd := own_nodup hk
  have hdis : ∀ b ∈ bs, b ≠ (q, 256 * n) := fun b hb e ↦ by
    have hx : (q, 256 * n) ∈ someBlock q (256 * n) := by rw [eb]; exact .head _
    exact (List.mem_append.mp hb).elim (fun hb ↦ (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 b hb _ hx e) fun hb ↦ (List.nodup_append.mp hnd).2.2 _ (List.mem_append_right _ hx) b hb e.symm
  have hbl : ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2) ∈ bs := Bind.bufs_mem (h0.table.2.symm ▸ hi) (b3 hn0)
  have hlin : LinAt st1.data.dmem (bufOf P i).lin.1 (tab d i).form.lin := lin_keep hT.form.lin.2 ((s1.blocks.same (hsub _ hbl) le_rfl).head (by simp only; omega))
  refine splat_loop (own := P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) (bs := bs) (l := (tab d i).form.lin) (bl := ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2)) (.inl ⟨rfl, rfl, rfl⟩) H hp ⟨hbl, rfl, by simp only; omega⟩ hq
    (by have := h.align; omega) (fun b hb ↦ ⟨hsub b hb, hdis b hb⟩) hlin (s1.rbp.trans h0.body.rbp) ((rg (v := .reg .r15) (by decide +kernel) : reg st1.data .r15 = reg m .r15).trans h.r15) (eax.trans h.rax) (fun st' h' r' hpc ↦ ?_) n 0 st1 rfl hn0
    ⟨k1, StayW.refl, fun _ _ _ _ ↦ rfl, rg (v := .lit 16) (by decide +kernel), rg (v := .var 26) (by decide +kernel), fun u hu ↦ absurd hu (by simp)⟩ hl1.2.2 r1
  have rr := fun q h1 h2 h3 ↦ h'.regs q h1 h2 h3
  have hd := h'.done
  rw [List.take_length] at hd
  exact .done _ (.inl ⟨hpc, hE.stay he H h'.stay h'.kept (fun _ h ↦ h) (rr .r14 (by decide) (by decide) (by decide)) (rr .r12 (by decide) (by decide) (by decide)), (rr .rbx (by decide) (by decide) (by decide)).trans (ebx.trans h.rbx),
    (rr .r13 (by decide) (by decide) (by decide)).trans (e13.trans h.r13), (rr .rax (by decide) (by decide) (by decide)).trans (eax.trans h.rax), ⟨(rr .rcx (by decide) (by decide) (by decide)).trans (ecx.trans h.len.1),
      (rr .r9 (by decide) (by decide) (by decide)).trans e9⟩, h.align, hd⟩)

end

end

#guard_axioms lin_alloc
#guard_axioms lin_fill

end ProverAsm.Bus.X64.Table.Prove.Msg
