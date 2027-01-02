module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltTrm
public import ProverAsm.Bus.X64.Balance.Runs.FilPush
import ProverAsm.Bus.X64.Balance.Runs.BuiltSumLoop
import ProverAsm.Bus.X64.Balance.Runs.BuiltSumHead
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A block is pushed in `leaf::prove_balance` (directives 1138 to 1065 or 1190)

- `Psh`: the block's words are in the frame and in the registers, its terms in the buffer `tb`, and the blocks' `Vec` is as `Blt` says (1159). `BlkK.moved`: the same blocks in a new buffer.
- `blk_words`: from the last coordinate (1138) to the push (1159), with a call of `grow_one` where the buffer is full, or a refused allocation.
- `blk_push`: the push (1159): the next block's head (1065), or past the blocks (1190).
- `blk_all`, `side_all`: all blocks of side `l`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.Callees (TermsAt LeafBlockAt)
open ProverAsm.Contract.Bus.BalanceCallees (leafBlockGrowOneLabel)
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters (E)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize)

@[expose] public section

/-- The blocks that each cut of the loops over the sides holds, without the `LeafBlock`s' buffer. -/
def bltRest (c : Call) (F : Fix) (cols : BitVec 64) (T : Nat → BitVec 64 × Nat) (n : Nat) (X : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  c.a.ps.heap.blocks ++ F.blocks c.a ++ vb 16 (cols, c.a.cols.length + 16) ++ (tmBlocks T n ++ X)

/-- **The words of a block to push**, beside what `Blt` has: its terms are in the buffer `tb`. -/
structure PshW (c : Call) (l b : Nat) (B : LeafBlock) (tb : BitVec 64 × Nat) (m : MachineData) : Prop where
  w32 : FW c m 32 (off (sidePtr c l) (40 * b)).toNat
  w144 : FW c m 144 (64 * l)
  terms : TermsIn m.dmem tb.1 B.terms
  le : B.terms.size ≤ tb.2
  ok : tb.1 ≠ 0 ∧ tb.1.toNat % 8 = 0 ∧ tb.2 < 2 ^ 63
  w112 : FW c m 112 B.kappa
  w120 : FW c m 120 B.rows
  limbs : ∀ t < 3, FW c m (272 + 8 * t) (limbW B.constPart t)
  rows : B.rows < 2 ^ 64
  rbx : reg m .rbx = BitVec.ofNat 64 B.offset
  r13 : reg m .r13 = BitVec.ofNat 64 B.terms.size
  r14 : reg m .r14 = tb.1
  r15 : reg m .r15 = BitVec.ofNat 64 tb.2

/-- **Block `b` is ready to be pushed** (directive 1159). -/
structure Psh [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (cols : BitVec 64) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat) (l b : Nat) (tb : BitVec 64 × Nat) (m : MachineData) : Prop where
  blk : BlkK c F s sp lines cols buf T l b (vb 48 tb) m
  words : PshW c l b (lbAt c.a s l b) tb m

/-- The ranges `L` are clear of the words of `BlkK` and of `PshW`, but the `Vec`'s capacity and address and the word at 8. -/
def pshClear (L : List (Nat × Nat)) : Bool :=
  globClear L && clear L 664 && clear L 16 && clear L 1112 24 && (clear L 64 && clear L 104 && clear L 232 && clear L 1136 24) && clear L 96 && clear L 160

end

public section

section
variable {c : Call} {F : Fix} {cols : BitVec 64} {buf tb : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {n : Nat} {X : List (BitVec 64 × Nat)}

theorem bltOwn_buf : (bltOwn c F cols buf T n X).Perm (vb 88 buf ++ bltRest c F cols T n X) := by
  unfold bltOwn bltRest lbBlocks tmBlocks
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, List.append_assoc (c.a.ps.heap.blocks ++ F.blocks c.a ++ vb 16 (cols, c.a.cols.length + 16) ++ vb 88 buf)]
  rw [← List.append_assoc (vb 88 buf)]
  exact List.Perm.append_right _ List.perm_append_comm

theorem bltOwn_push : (bltOwn c F cols buf (setAt T n tb) (n + 1) []).Perm (bltOwn c F cols buf T n (vb 48 tb)) := by
  unfold bltOwn
  rw [List.append_nil]
  exact List.Perm.append_left _ (List.Perm.append_left _ (lbBlocks_push.trans List.perm_append_comm))

/-- The blocks beside the buffer are none of it. -/
theorem rest_ne [Kraken.Labels] {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {δ : Nat} (hb : Body c σ' lines (bltOwn c F cols buf T n X) δ m) (h0 : buf.2 ≠ 0) :
    (buf.1, 88 * buf.2) ∈ bltOwn c F cols buf T n X ∧ ∀ b ∈ bltRest c F cols T n X, b ∈ bltOwn c F cols buf T n X ∧ b ≠ (buf.1, 88 * buf.2) := by
  have hnd := (bltOwn_buf (X := X)).nodup_iff.mp (ProverAsm.Whir.Open.own_nodup hb.call)
  rw [vb_pos h0] at hnd
  refine ⟨bltOwn_buf.mem_iff.mpr (List.mem_append_left _ (vb_mem h0)), fun b hx ↦ ⟨bltOwn_buf.mem_iff.mpr (List.mem_append_right _ hx), fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hx)⟩⟩

theorem rest_own0 {x : BitVec 64 × Nat} : ∀ b ∈ x :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ vb 16 (cols, c.a.cols.length + 16)), b ∈ x :: bltRest c F cols T n X := fun _ hb ↦
  (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)

theorem rest_terms {i : Nat} (hi : i < n) {x : BitVec 64 × Nat} (hx : x ∈ vb 48 (T i)) : x ∈ bltRest c F cols T n X := List.mem_append_right _ (List.mem_append_left _ (tm_mem hi hx))

theorem rest_x {x : BitVec 64 × Nat} (hx : x ∈ X) : x ∈ bltRest c F cols T n X := List.mem_append_right _ (List.mem_append_right _ hx)

theorem rest_sub {x : BitVec 64 × Nat} : ∀ b ∈ x :: bltRest c F cols T n X, b ∈ x :: bltOwn c F cols buf T n X := fun _ hb ↦
  (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (bltOwn_buf.mem_iff.mpr (List.mem_append_right _ hb))

end

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf buf' tb : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l b i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}
  {N : Nat → Nat} {bs : List LeafBlock} {X X' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)}

omit [Host] in
theorem PshW.keep {B : LeafBlock} {own : List (BitVec 64 × Nat)} (h : PshW c l b B tb m) (hs : Stay c L ((balancePs c.m0, 288) :: own) m m') (ho : ∀ x ∈ vb 48 tb, x ∈ own) (hc : (clear L 32 && clear L 144 && clear L 112 && clear L 120 && clear L 272 24) = true)
    (hr : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg m' r = reg m r) : PshW c l b B tb m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  exact ⟨hs.fw h.w32 c1 (by decide), hs.fw h.w144 c2 (by decide), TermsIn.move h.terms (Eqs.moved (hs.held (held_vb (b := tb) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (ho x hx)) h.le))), h.le, h.ok, hs.fw h.w112 c3 (by decide), hs.fw h.w120 c4 (by decide),
    fun t ht ↦ hs.fw (h.limbs t ht) (clear_sub c5 (by omega) (by omega)) (by omega), h.rows, (hr _ (by simp)).trans h.rbx, (hr _ (by simp)).trans h.r13, (hr _ (by simp)).trans h.r14, (hr _ (by simp)).trans h.r15⟩

omit [Host] in
/-- The `Vec` of the blocks in the frame. -/
theorem Blt.hdr [Kraken.Labels] (h : Blt c F s sp lines cols N bs buf T X m) : FW c m 648 buf.2 ∧ FW c m 656 buf.1.toNat ∧ FW c m 664 bs.length ∧ bs.length ≤ buf.2 := by
  obtain ⟨⟨⟨cap, u0, u1, u2, hr1, hr2, hr3⟩, u3⟩, -, -⟩ := h.blocks
  have hc' : cap = buf.2 := by rw [← usize_word u0, usize_word u3]
  rw [bf_off] at u1 u2
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt u3, ProverAsm.Bus.X64.wordAt_of_usizeAt u1, ProverAsm.Bus.X64.wordAt_of_usizeAt u2, by omega⟩

/-- **The blocks' buffer moved** to `buf'`. -/
theorem BlkK.moved (C : BltLib k Sr c s0) (h : BlkK c F s sp lines cols buf T l b X m) (hb : Body c σ' lines (bltOwn c F cols buf' T (front c.a s l b).length X') 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: bltRest c F cols T (front c.a s l b).length X) m m') (hc : pshClear L = true)
    (w0 : FW c m' 648 buf'.2) (w1 : FW c m' 656 buf'.1.toNat) (w2 : FW c m' 8 buf'.1.toNat) (hp : buf'.1 ≠ 0 ∧ buf'.1.toNat % 8 = 0) (hlt : (front c.a s l b).length < buf'.2) (hm : Moved m.dmem m'.dmem buf.1 buf'.1 (88 * (front c.a s l b).length))
    (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp) : BlkK c F s sp lines cols buf' T l b X' m' := by
  simp only [pshClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
  obtain ⟨-, -, w3, -⟩ := h.blt.hdr
  have hlv := ProverAsm.Whir.Open.own_live hb.call (bltOwn_buf.mem_iff.mpr (List.mem_append_left _ (vb_mem (k := 88) (b := buf') (by omega))))
  have h63 := hlv.2.2.2.1
  simp only at h63
  refine ⟨⟨h.blt.glob.keep C.entry hb ⟨hs.fr, hs.own.sub rest_own0⟩ c1, blocks_moved h.blt.blocks (vecOf_words w0 w1 (hs.fw w3 c2 (by decide)) (by omega) (by omega) hp) hlv.2.1 hm fun i hi ↦ Eqs.moved (hs.held (held_vb (b := T i) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (rest_terms hi hx)) (Nat.le_refl _))),
      hs.fw h.blt.num c3 (by decide), w2, fun i hi ↦ hs.fw (h.blt.lens i hi) (clear_sub c4 (by omega) (by omega)) (by omega)⟩, h.side.keep hs (by simp only [Bool.and_eq_true]; exact c5), h.range, hs.fw h.w96 c6 (by decide), hs.fw h.w160 c7 (by decide), h12.trans h.r12, hbp.trans h.rbp⟩

/-- **The block's words are read, and its `Vec` has room** (1138 to 1159), or a refused allocation. -/
theorem blk_words (C : BltLib k Sr c s0) (hl : l < 3) (h : TrmEnd c F s sp lines cols buf T l b tb st.data) (hpc : st.pc = Host.addrOf (k + 1138)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ buf' st2, Psh c F s sp lines cols buf' T l b tb st2.data → (front c.a s l b).length < buf'.2 → st2.pc = Host.addrOf (k + 1159) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.trm.blk.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) 0 st.data := hB.body
  have hr := h.trm.blk.range
  have hfl := front_length_le hE.call.inputs.bounded s hl (Nat.le_of_lt hr)
  have hκ := blk_kappa_le hE.call.inputs.bounded hl hr
  have hle := offs_le c.a hl hr
  have hlt := sumK_lt hE.call.inputs.bounded hl
  obtain ⟨n, en⟩ : ∃ n, n = (front c.a s l b).length := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = lbAt c.a s l b := ⟨_, rfl⟩
  obtain ⟨z0, z1, z2, z3⟩ := h.trm.blk.blt.hdr
  obtain ⟨⟨⟨cap, u0, u1, u2, hc1, hc2, hc3, hc4⟩, hT⟩, hcap⟩ := (show TermsAt st.data.dmem (bf c.m0 1392) tb.1 B.terms ∧ UsizeAt st.data.dmem (bf c.m0 1392) tb.2 from eB ▸ ⟨h.trm.terms, h.trm.cap⟩)
  have hc' : cap = tb.2 := by rw [← usize_word u0, usize_word hcap]
  subst hc'
  have hk : BytesAt st.data.dmem (bf c.m0 2080) B.constPart.toBytes := eB ▸ h.trm.const
  rw [bf_off] at u1 u2
  obtain ⟨P, p0, p1, -⟩ := off_entry (b := b) hl hB.words0 hr (own := bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) own_blocks
  obtain ⟨-, -, d24, d32, -⟩ := blk_data hE hl hr (fun q hq ↦ hb.inputs hE hq)
  have hsn := blk_seen hE hb (by omega) hl (o := 40 * b) (n := 40) (by decide) (by omega)
  have kw : ∀ t < 3, FW c st.data (2080 + 8 * t) (BitVec.ofNat 64 (limbW B.constPart t)).toNat := fun t ht ↦ by
    have := un (e_usize hk ht)
    rwa [bf_off] at this
  have eo : (sideLay c.a l).offsets.getD b 0 = B.offset := by rw [eB]; rfl
  have eκ : (blkAt c.a l b).kappa = B.kappa := by rw [eB]; rfl
  have er : (blkAt c.a l b).rows = B.rows := by rw [eB]; rfl
  rw [eo] at p0 hle
  rw [eκ] at d24 hκ hle
  rw [er] at d32
  have h2 := Nat.two_pow_pos B.kappa
  have hnum := h.trm.blk.blt.num
  rw [← en] at hnum hfl z2 z3
  have W : Walk k c _ _ _ _ (bkG l) _ _ := walkC (i := 1138) (ret := 1157) (rsN := [(18, 40), (19, 8)]) (vs := [off (sidePtr c l) (40 * b), off (F.offs l) (8 * b), BitVec.ofNat 64 b, F.offs l, BitVec.ofNat 64 (limbW B.constPart 0), BitVec.ofNat 64 (limbW B.constPart 1), BitVec.ofNat 64 (limbW B.constPart 2), BitVec.ofNat 64 tb.2, tb.1, BitVec.ofNat 64 B.terms.size, BitVec.ofNat 64 n, BitVec.ofNat 64 buf.2, BitVec.ofNat 64 B.kappa, BitVec.ofNat 64 B.rows, BitVec.ofNat 64 B.offset])
    (regs := [(.rbp, .var 20), (.rax, frP (1296 + 32 * l))])
    (words := [Whir.Rec.Kit.fw (1304 + 32 * l) (.var 21), Whir.Rec.Kit.fw 32 (.var 18), Whir.Rec.Kit.fw 2080 (.var 22), Whir.Rec.Kit.fw 2088 (.var 23), Whir.Rec.Kit.fw 2096 (.var 24), Whir.Rec.Kit.fw 1392 (.var 25), Whir.Rec.Kit.fw 1400 (.var 26), Whir.Rec.Kit.fw 1408 (.var 27), Whir.Rec.Kit.fw 16 (.var 28), Whir.Rec.Kit.fw 648 (.var 29), ⟨1, 24, 8, .var 30⟩, ⟨1, 32, 8, .var 31⟩, ⟨2, 0, 8, .var 32⟩])
    (al := entryAl 21 20 2 8 ++ [(.var 18, 1, 0)]) (os := [112, 272, 2080]) (ls := []) (vr := []) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr hsn.seen
      · obtain rfl := List.mem_singleton.mp hr
        exact .inl P)
    (List.pairwise_pair.mpr (hsn.apart (fun b hx ↦ (ProverAsm.Whir.Open.own_live hb.call hx).2.1) P)) ⟨rv h.trm.blk.rbp, h.rax.trans (frP_ev rfl).symm, trivial⟩
    ⟨⟨rfl, by show 8 ≤ 1304 + 32 * l + 8 + 8 * 0; omega, Nat.zero_le _, wv p1⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.trm.w32⟩, ⟨rfl, by decide, Nat.zero_le _, wv (kw 0 (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (kw 1 (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (kw 2 (by decide))⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (un hcap)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (ProverAsm.Bus.X64.wordAt_of_usizeAt u1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (un u2)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hnum)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn z0)⟩,
      ⟨rfl, by decide, (by decide : 1 ≤ 2), wv (un d24)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv (un d32)⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv (by rw [show adr c _ 2 0 = off (F.offs l) (8 * b) from off_zero _]; exact p0)⟩, trivial⟩
    (fun w hw ↦ (List.mem_append.mp hw).elim (by
        intro hw'
        refine entry_al (p := F.offs l) (q := off (F.offs l) (8 * b)) (b := b) ?_ ?_ ?_ ?_ w hw'
        · rfl
        · rfl
        · rfl
        · rfl)
      fun hw ↦ by
        obtain rfl := List.mem_singleton.mp hw
        exact var_eval.trans (BitVec.add_zero _).symm) (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  generalize hv : [off (sidePtr c l) (40 * b), off (F.offs l) (8 * b), BitVec.ofNat 64 b, F.offs l, BitVec.ofNat 64 (limbW B.constPart 0), BitVec.ofNat 64 (limbW B.constPart 1), BitVec.ofNat 64 (limbW B.constPart 2), BitVec.ofNat 64 tb.2, tb.1, BitVec.ofNat 64 B.terms.size, BitVec.ofNat 64 n, BitVec.ofNat 64 buf.2, BitVec.ofNat 64 B.kappa, BitVec.ofNat 64 B.rows, BitVec.ofNat 64 B.offset] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval ((bkG l).envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  refine W.go (bkG_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  have g : ∀ {o : Nat} {x : Sym} {y : Nat}, frIs (bkG l) o x lf = true → x.eval ((bkG l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 y → y < 2 ^ 64 → FW c st2.data o y := fun h e hy ↦ by
    have := W.word hll h (by omega) (Nat.zero_le _)
    rw [e] at this
    exact uwF this hy
  have words : bkGAre l lf = true → Stay c (frOf bkGLim) ((balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) st.data st2.data → PshW c l b (lbAt c.a s l b) tb st2.data := fun hg t ↦ by
    simp only [bkGAre, Bool.and_eq_true] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := hg
    refine ⟨t.fw h.trm.w32 (by decide) (by decide), t.fw h.trm.w144 (by decide) (by decide), ?_, eB ▸ hc1, ⟨hc3, hc4, hc2⟩, ?_, ?_, fun t ht ↦ ?_, eB ▸ d32.1, ?_, ?_, ?_, ?_⟩
    · rw [← eB]
      exact TermsIn.move hT (Eqs.moved (t.held (held_vb (b := tb) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_left _ hx))) hc1)))
    · rw [← eB]; exact g g6 (v (by rw [← hv]; rfl)) (by omega)
    · rw [← eB]; exact g g7 (v (by rw [← hv]; rfl)) d32.1
    · rw [← eB]
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · exact g g8 (v (by rw [← hv]; rfl)) (limbW_lt _ _)
      · exact g g9 (v (by rw [← hv]; rfl)) (limbW_lt _ _)
      · exact g g10 (v (by rw [← hv]; rfl)) (limbW_lt _ _)
    · rw [← eB]; exact (regIs_eval hll g2).trans (v (by rw [← hv]; rfl))
    · rw [← eB]; exact (regIs_eval hll g3).trans (v (by rw [← hv]; rfl))
    · exact (regIs_eval hll g4).trans (v (by rw [← hv]; rfl))
    · exact (regIs_eval hll g5).trans (v (by rw [← hv]; rfl))
  have v28 := v (j := 28) (x := BitVec.ofNat 64 n) (by rw [← hv]; rfl)
  have v29 := v (j := 29) (x := BitVec.ofNat 64 buf.2) (by rw [← hv]; rfl)
  have v20 := v (j := 20) (x := BitVec.ofNat 64 b) (by rw [← hv]; rfl)
  have hbp : bkGAre l lf = true → reg st2.data .rbp = reg st.data .rbp := fun hg ↦ by
    simp only [bkGAre, Bool.and_eq_true] at hg
    exact (regIs_eval hll hg.1.1.1.1.1.1.1.1.1).trans (v20.trans h.trm.blk.rbp.symm)
  have hb63 : buf.2 < 2 ^ 63 := by
    obtain ⟨⟨⟨cap, u0, -, -, -, h3, -⟩, u3⟩, -, -⟩ := h.trm.blk.blt.blocks
    rwa [← usize_word u3, usize_word u0]
  simp only [bkGLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ | ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩
  · obtain ⟨b2, t2, r2⟩ := W.still hll l2 (by decide)
    have hne := of_decide_eq_true (ne_word (by omega) (by omega) v28 v29 (has_eval l3 hll.2.1))
    have sub : ∀ y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length [], y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb) := fun y hy ↦
      (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self) fun hy ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_right _ hy))
    exact cont buf st2 ⟨h.trm.blk.keep C b2 ⟨t2.fr, t2.own.sub sub⟩ (by decide) (r2 _ (by simp)) (hbp l4), words l4 t2⟩ (by omega) (at_pc hll (beq_iff_eq.mp l1)) hs2
  · obtain ⟨p1, p2, b2, t2, r2⟩ := W.calls hll l1 (by decide)
    have hfull : n = buf.2 := not_not.mp (of_decide_eq_false (ne_word (by omega) (by omega) v28 v29 (has_eval l2 hll.2.1)))
    have w2 := words l4 t2
    have t2r : Stay c (frOf bkGLim) ((balancePs c.m0, 288) :: bltRest c F cols T (front c.a s l b).length (vb 48 tb)) st.data st2.data := ⟨t2.fr, t2.own.sub rest_sub⟩
    refine (b2.perm bltOwn_buf.symm).growOne (size := 88) (o := 648) (ts := buf) C.jobs block_grow_callee C.block hE (by omega) p1 (by decide) ((regIs_eval hll l3).trans (W.frP _)) (t2.fw z0 (by decide) (by decide)) (t2.fw z1 (by decide) (by decide)) (by omega) hs2 hR fun σ3 buf' st3 p3 b3 t3 r3 y0 y1 hcc h0 h8 hmv s3 ↦ ?_
    have b3' := b3.perm (bltOwn_buf (buf := buf') (T := T) (F := F) (cols := cols) (n := (front c.a s l b).length) (X := vb 48 tb))
    have w3 := w2.keep t3 (fun x hx ↦ rest_x hx) (by decide) (fun r hr ↦ r3 r (by revert r; decide))
    have W4 : Walk k c _ _ _ _ bkH _ _ := walkL (i := 1157) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 656 (.var 18)]) (vs := [buf'.1]) hE C.placed (by omega) b3' (p3.trans p2) trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv y1⟩, trivial⟩
    refine W4.go bkH_walk s3 fun lf4 st4 hlf4 hl4 hs4 ↦ ?_
    simp only [bkHLf, atStill, Bool.and_eq_true] at hlf4
    obtain ⟨⟨m1, m2⟩, m3⟩ := hlf4
    obtain ⟨b4, t4, r4⟩ := W4.still hl4 m2 (by decide)
    have y8 := W4.word hl4 m3 (by decide) (Nat.zero_le _)
    rw [var_eval] at y8
    have t4r : Stay c (frOf [(0, 16, 24)]) ((balancePs c.m0, 288) :: bltRest c F cols T (front c.a s l b).length (vb 48 tb)) st3.data st4.data := ⟨t4.fr, t4.own.sub rest_sub⟩
    have t14 : Stay c ((648, 664) :: (8, 16) :: frOf bkGLim) ((balancePs c.m0, 288) :: bltRest c F cols T (front c.a s l b).length (vb 48 tb)) st.data st4.data := ((⟨t2r.fr.mono (by decide), t2r.own⟩ : Stay c ((648, 664) :: (8, 16) :: frOf bkGLim) _ _ _).more t3 (fun _ h ↦ h) (by decide)).more t4r (fun _ h ↦ h) (by decide)
    have hlt' : n < buf'.2 := by rw [hcc]; omega
    have mv : Moved st.data.dmem st4.data.dmem buf.1 buf'.1 (88 * (front c.a s l b).length) := fun i hi ↦ by
      have h1 := t2.held (.inr ⟨_, List.mem_cons_of_mem _ (bltOwn_buf.mem_iff.mpr (List.mem_append_left _ (vb_mem (k := 88) (b := buf) (by omega)))), rfl, Nat.le_refl _⟩) i (by simp only; omega)
      have h2 := hmv i (by omega)
      have h3 := t4.held (.inr ⟨_, List.mem_cons_of_mem _ (bltOwn_buf.mem_iff.mpr (List.mem_append_left _ (vb_mem (k := 88) (b := buf') (by omega)))), rfl, Nat.le_refl _⟩) i (by simp only; omega)
      exact h3.trans (h2.trans h1)
    refine cont buf' st4 ⟨h.trm.blk.moved C b4 t14 (by decide) (t4.fw y0 (by decide) (by decide)) (t4.fw y1 (by decide) (by decide)) y8 ⟨h0, h8⟩ (by omega) mv ((r4 _ (by simp)).trans ((r3 _ rfl).trans (r2 _ (by simp)))) ((r4 _ (by simp)).trans ((r3 _ rfl).trans (hbp l4))), ?_⟩ (by omega) (at_pc hl4 (beq_iff_eq.mp m1)) hs4
    exact w3.keep t4r (fun x hx ↦ rest_x hx) (by decide) (fun r hr ↦ r4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))

/-- **Block `b` is pushed** (1159): the head of the next block (1065), or past the blocks (1190). -/
theorem blk_push (C : BltLib k Sr c s0) (hl : l < 3) (h : Psh c F s sp lines cols buf T l b tb st.data) (hlt : (front c.a s l b).length < buf.2) (hpc : st.pc = Host.addrOf (k + 1159)) (hs : Reaches s0 st)
    (next : ∀ T st2, BlkAt c F s sp lines cols buf T l (b + 1) st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (done : ∀ T st2, SideEnd c F s sp lines cols buf T l st2.data → st2.pc = Host.addrOf (k + 1190) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.blk.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l b).length (vb 48 tb)) 0 st.data := hB.body
  have hr := h.blk.range
  have hfl := front_length_le hE.call.inputs.bounded s hl (Nat.le_of_lt hr)
  have hn := side_len hE.call.inputs.bounded hl
  have hκ := blk_kappa_le hE.call.inputs.bounded hl hr
  have hle := offs_le c.a hl hr
  have hsk := sumK_lt hE.call.inputs.bounded hl
  obtain ⟨n, en⟩ : ∃ n, n = (front c.a s l b).length := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = lbAt c.a s l b := ⟨_, rfl⟩
  have eo : (sideLay c.a l).offsets.getD b 0 = B.offset := by rw [eB]; rfl
  have eκ : (blkAt c.a l b).kappa = B.kappa := by rw [eB]; rfl
  have es : B.side = l := by rw [eB]; rfl
  have eon : B.onto = false := by rw [eB]; rfl
  rw [eo] at hle
  rw [eκ] at hκ hle
  have h2 := Nat.two_pow_pos B.kappa
  obtain ⟨z0, z1, z2, -⟩ := h.blk.blt.hdr
  obtain ⟨hfm, hne⟩ := rest_ne hb (by omega)
  have hnum := h.blk.blt.num
  have hw : PshW c l b B tb st.data := eB ▸ h.words
  have hlb := hw.limbs
  rw [← en] at hnum hfl z2 hlt
  have W : Walk k c _ _ _ _ (bkI l) _ _ := walkC (i := 1159) (ret := 0) (rsN := [(18, 88)]) (vs := [off buf.1 (88 * n), BitVec.ofNat 64 b, BitVec.ofNat 64 B.offset, BitVec.ofNat 64 B.terms.size, tb.1, BitVec.ofNat 64 tb.2, buf.1, BitVec.ofNat 64 n, off (sidePtr c l) (40 * b), BitVec.ofNat 64 B.kappa, BitVec.ofNat 64 B.rows, BitVec.ofNat 64 (limbW B.constPart 0), BitVec.ofNat 64 (limbW B.constPart 1), BitVec.ofNat 64 (limbW B.constPart 2), off (sidePtr c l) (40 * (sideBlks c.a l).length)])
    (regs := [(.rbp, .var 19), (.rbx, .var 20), (.r13, .var 21), (.r14, .var 22), (.r15, .var 23)])
    (words := [Whir.Rec.Kit.fw 8 (.var 24), Whir.Rec.Kit.fw 16 (.var 25), Whir.Rec.Kit.fw 32 (.var 26), Whir.Rec.Kit.fw 96 (.lit l), Whir.Rec.Kit.fw 112 (.var 27), Whir.Rec.Kit.fw 120 (.var 28), Whir.Rec.Kit.fw 272 (.var 29), Whir.Rec.Kit.fw 280 (.var 30), Whir.Rec.Kit.fw 288 (.var 31), Whir.Rec.Kit.fw 232 (.var 32), Whir.Rec.Kit.fw 160 (.lit 192153584101141162), Whir.Rec.Kit.fw 144 (.lit (64 * l)), Whir.Rec.Kit.fw 64 (frP (1296 + 32 * l))])
    (al := entryAl 24 25 1 88) (os := [112, 272]) (ls := []) (vr := []) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact .inl ⟨Nat.zero_lt_succ 87, _, hfm, 88 * n, rfl, show 88 * n + 88 ≤ 88 * buf.2 by omega⟩) (List.pairwise_singleton _ _) ⟨rv h.blk.rbp, rv hw.rbx, rv hw.r13, rv hw.r14, rv hw.r15, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv h.blk.blt.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hnum)⟩, ⟨rfl, by decide, Nat.zero_le _, wv hw.w32⟩, ⟨rfl, (by decide : 8 ≤ 96 + 8 + 8 * 0), Nat.zero_le _, by rw [lit_eval]; exact wn h.blk.w96⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hw.w112)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hw.w120)⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv (wn (hlb 0 (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (hlb 1 (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (hlb 2 (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.blk.side.w232⟩, ⟨rfl, by decide, Nat.zero_le _, by rw [lit_eval]; exact wn h.blk.w160⟩,
      ⟨rfl, (by decide : 8 ≤ 144 + 8 + 8 * 0), Nat.zero_le _, by rw [lit_eval]; exact wn hw.w144⟩, ⟨rfl, (by decide : 8 ≤ 64 + 8 + 8 * 0), Nat.zero_le _, pw h.blk.side.w64 (frP_ev rfl)⟩, trivial⟩
    (by
      refine entry_al (p := buf.1) (q := off buf.1 (88 * n)) (b := n) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl) (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  generalize hv : [off buf.1 (88 * n), BitVec.ofNat 64 b, BitVec.ofNat 64 B.offset, BitVec.ofNat 64 B.terms.size, tb.1, BitVec.ofNat 64 tb.2, buf.1, BitVec.ofNat 64 n, off (sidePtr c l) (40 * b), BitVec.ofNat 64 B.kappa, BitVec.ofNat 64 B.rows, BitVec.ofNat 64 (limbW B.constPart 0), BitVec.ofNat 64 (limbW B.constPart 1), BitVec.ofNat 64 (limbW B.constPart 2), off (sidePtr c l) (40 * (sideBlks c.a l).length)] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval ((bkI l).envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v19 := v (j := 19) (x := BitVec.ofNat 64 b) (by rw [← hv]; rfl)
  have v25 := v (j := 25) (x := BitVec.ofNat 64 n) (by rw [← hv]; rfl)
  have v32 := v (j := 32) (x := off (sidePtr c l) (40 * (sideBlks c.a l).length)) (by rw [← hv]; rfl)
  have en' : nextS.eval ((bkI l).envAt k (pG c.m0 vs) st.data) = off (sidePtr c l) (40 * (b + 1)) := by
    rw [nextS, plus_eval, lit_eval, v (j := 26) (x := off (sidePtr c l) (40 * b)) (by rw [← hv]; rfl), BitVec.add_comm, ← off, off_add]; rfl
  have e1 : ∀ {j x : Nat}, (Sym.var j).eval ((bkI l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 x → (plus (.var j) (.lit 1)).eval ((bkI l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (x + 1) := fun h ↦ by rw [plus_eval, h, lit_eval, ← BitVec.ofNat_add]
  refine W.go (bkI_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  simp only [bkILf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, l2⟩, ebx⟩, ebp⟩, e9⟩, e10⟩, e11⟩, e14⟩, e15⟩, w16⟩, w664⟩, ws⟩, by80⟩ := hlf
  obtain ⟨b2, t2, o2, r2⟩ := W.wrote (p := buf.1) (N := 88 * buf.2) (x := off buf.1 (88 * n)) (n := 88) (j := 0) hll l2 (by decide) (by rw [← hv]; rfl) hfm (by decide) rfl (by omega)
  have t2 := t2 _ hne
  have f16 := W.word hll w16 (by decide) (Nat.zero_le _)
  have f664 := W.word hll w664 (by decide) (Nat.zero_le _)
  rw [e1 v25] at f16 f664
  have f16 : FW c st2.data 16 (n + 1) := uwF f16 (by omega)
  have f664 : FW c st2.data 664 (n + 1) := uwF f664 (by omega)
  have y1 := W.byte (r := 1) (o := 80) (v := .lit 0) hll (by simp only [byteIs, Bool.and_eq_true] at by80; exact by80.1) (by decide) (by rw [W.regions]; exact (by decide : 80 < 88))
  have hT : TermsIn st2.data.dmem tb.1 B.terms := hw.terms.move (Eqs.moved (t2.held (held_vb (b := tb) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (rest_x hx)) hw.le)))
  simp only [List.zipIdx, List.all_cons, List.all_nil, Bool.and_true] at ws
  have h80 : st2.data.dmem.get? (off (off buf.1 (88 * n)) 80) = some (if B.onto then 1 else 0) := by
    rw [eon]
    have y1 := y1
    rw [lit_eval] at y1
    subst hv
    exact y1
  obtain ⟨hL, hU⟩ := slot_block (q := tb) (b := B) (r := 1) (x := off buf.1 (88 * n)) W hll (fun _ ↦ by rw [← hv]; rfl) ⟨Nat.le_refl _, Nat.le_refl 1⟩ ws (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (by rw [lit_eval, es]) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl)) (v (by rw [← hv]; rfl))
    hw.ok.2.2 hw.le ⟨hw.ok.1, hw.ok.2.1⟩ (by omega) (by omega) (by omega) hw.rows h80 hT
  have hb63 : buf.2 < 2 ^ 63 ∧ buf.1 ≠ 0 ∧ buf.1.toNat % 8 = 0 := by
    obtain ⟨⟨⟨cap, u0, -, -, -, h3, h4⟩, u3⟩, -, -⟩ := h.blk.blt.blocks
    exact ⟨by rwa [← usize_word u3, usize_word u0], h4⟩
  have hBl : LeafBlocksAt st2.data.dmem (bf c.m0 648) buf (setAt T n tb) (front c.a s l (b + 1)) := by
    rw [front_succ, ← eB]
    subst en
    exact blocks_push h.blk.blt.blocks (vecOf_words (t2.fw z0 (by decide) (by decide)) (t2.fw z1 (by decide) (by decide)) f664 (by omega) hb63.1 hb63.2) (fun i hi ↦ o2 i (by omega) (by omega)) (fun i hi ↦ Eqs.moved (t2.held (held_vb (b := T i) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (rest_terms hi hx)) (Nat.le_refl _)))) hL hU hw.le
  have hlen : (front c.a s l (b + 1)).length = n + 1 := by rw [front_succ, List.length_append, ← en]; rfl
  have b2' : Body c σ1 lines (bltOwn c F cols buf (setAt T n tb) (front c.a s l (b + 1)).length []) 0 st2.data := by
    rw [hlen]
    subst en
    exact b2.perm bltOwn_push
  have hBlt : Blt c F s sp lines cols (lensN c.a s (l + 1)) (front c.a s l (b + 1)) buf (setAt T n tb) [] st2.data :=
    ⟨h.blk.blt.glob.keep hE b2' ⟨t2.fr, t2.own.sub rest_own0⟩ (by decide), hBl, by rw [hlen]; exact f16, t2.fw h.blk.blt.ptr (by decide) (by decide), fun i hi ↦ t2.fw (h.blk.blt.lens i hi) (by clear * - hi; revert i; decide) (by omega)⟩
  have hw40 := side_wrap hE hl
  have hnx : ∀ t, has (eqC nextS (.var 32)).not t lf = true → decide (b + 1 ≠ (sideBlks c.a l).length) = t := fun t ht ↦ by
    have h0 := not_eval (has_eval ht hll.2.1)
    rw [eqC_eval, en', v32] at h0
    have e : off (sidePtr c l) (40 * (b + 1)) = off (sidePtr c l) (40 * (sideBlks c.a l).length) ↔ b + 1 = (sideBlks c.a l).length := ⟨fun h ↦ by
      have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp h)
      rw [nat64 (by omega), nat64 (by omega)] at this
      omega, fun h ↦ by rw [h]⟩
    simp only [e] at h0
    rw [decide_not, h0, Bool.not_not]
  rcases hstop with ⟨p, q⟩ | ⟨p, q⟩
  · have hne := of_decide_eq_true (hnx _ q)
    exact next _ st2 ⟨hBlt, h.blk.side.keep t2 (by decide), by omega, (regIs_eval hll e9).trans lit_eval, (regIs_eval hll e10).trans lit_eval, (regIs_eval hll e11).trans lit_eval, (r2 _ (by simp)).trans h.blk.r12, (regIs_eval hll e14).trans lit_eval, (regIs_eval hll e15).trans (W.frP _), (regIs_eval hll ebp).trans (e1 v19), (regIs_eval hll ebx).trans en'⟩ (at_pc hll (beq_iff_eq.mp p)) hs2
  · have hne := not_not.mp (of_decide_eq_false (hnx _ q))
    rw [hne] at hBlt
    exact done _ st2 ⟨hBlt, (regIs_eval hll e9).trans lit_eval, (regIs_eval hll e10).trans lit_eval, (regIs_eval hll e11).trans lit_eval, (regIs_eval hll e14).trans lit_eval⟩ (at_pc hll (beq_iff_eq.mp p)) hs2

/-- **All blocks of side `l`** from block `b` on, or a refused allocation. -/
theorem blk_all (C : BltLib k Sr c s0) (hl : l < 3) (hR : ∀ st', BalanceRefused k s0 st' → R st') (done : ∀ buf T st2, SideEnd c F s sp lines cols buf T l st2.data → st2.pc = Host.addrOf (k + 1190) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n b buf T st, n = (sideBlks c.a l).length - b → BlkAt c F s sp lines cols buf T l b st.data → st.pc = Host.addrOf (k + 1065) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, _, _, e, h, _, _ => absurd h.range (by omega)
  | n + 1, b, buf, T, _, e, h, hpc, hs => by
    have fin : ∀ tb st2, TrmEnd c F s sp lines cols buf T l b tb st2.data → st2.pc = Host.addrOf (k + 1138) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 := fun tb st2 h2 p2 s2 ↦
      blk_words C hl h2 p2 s2 hR fun buf' st3 h3 hlt p3 s3 ↦ blk_push C hl h3 hlt p3 s3 (fun T' st4 h4 p4 s4 ↦ blk_all C hl hR done n (b + 1) buf' T' st4 (by omega) h4 p4 s4) fun T' st4 h4 p4 s4 ↦ done buf' T' st4 h4 p4 s4
    exact blk_head C hl h hpc hs fun st1 h1 p1 s1 ↦ blk_alloc C hl h1 p1 s1 hR (fun tb st2 h2 p2 s2 ↦ crd_all C hl hR fin _ 0 tb st2 rfl h2 p2 s2) fin

/-- **Side `l`**, from its head (915) past its blocks (1190), or a refused allocation. -/
theorem side_all (C : BltLib k Sr c s0) (hl : l < 3) (h : SideAt c F s sp lines cols buf T l st.data) (hpc : st.pc = Host.addrOf (k + 915)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (done : ∀ buf T st2, SideEnd c F s sp lines cols buf T l st2.data → st2.pc = Host.addrOf (k + 1190) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have next : ∀ st2, BlkAt c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 := fun st2 h2 p2 s2 ↦ blk_all C hl hR done _ 0 buf T st2 rfl h2 p2 s2
  exact side_head C hl h hpc hs (done buf T) (fun st2 h2 p2 s2 ↦ sumB_all C hl next _ _ st2 (Nat.le_refl _) h2 p2 s2) (fun st2 h2 p2 s2 ↦ sumC_all C hl next _ _ st2 (Nat.le_refl _) h2 p2 s2) fun st2 h2 p2 s2 ↦ sumD_all C hl next _ _ st2 rfl h2 p2 s2

end

#guard_axioms side_all

end

end ProverAsm.Bus.X64.Balance.CutState
