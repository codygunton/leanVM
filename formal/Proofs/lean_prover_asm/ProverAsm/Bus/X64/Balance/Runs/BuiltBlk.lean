module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltSum
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.SamplesStep
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The start of a block in `leaf::prove_balance` (directives 1065 to 1105 or 1138)

- `BlkK`: what the frame has while block `b` of side `l` is made. `TrmAt i`: its first `i` coordinates are in its terms (1105, and 1138 for all of them).
- `blk_head`: from the head of block `b` (1065) to 1084; none of its three panics can happen.
- `blk_alloc`: the buffer of the terms, or a refused allocation: to the first coordinate (1105), or past them (1138) where the block has none.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.Callees (TermsAt)
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters (E)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

@[expose] public section

/-- Word `t` of the element at `a`. -/
def wdOf (d : DataMem) (a : BitVec 64) (t : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf d (off a (8 * t)) 8)

section
variable [Kraken.Labels] (c : Call) (F : Fix) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (cols : BitVec 64) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat)

/-- **What the frame and RBP have while block `b` of side `l` is made**, the blocks `X` beside those of the blocks before. -/
structure BlkK (l b : Nat) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  blt : Blt c F s sp lines cols (lensN c.a s (l + 1)) (front c.a s l b) buf T X m
  side : SideK c F s l m
  range : b < (sideBlks c.a l).length
  w96 : FW c m 96 l
  w160 : FW c m 160 192153584101141162
  r12 : reg m .r12 = BitVec.ofNat 64 16
  rbp : reg m .rbp = BitVec.ofNat 64 b

/-- **Block `b` starts** (directive 1084): its constant is the side's `β`. -/
structure BlkB (l b : Nat) (m : MachineData) : Prop where
  blk : BlkK c F s sp lines cols buf T l b [] m
  r11 : reg m .r11 = BitVec.ofNat 64 (64 * l)
  r15 : reg m .r15 = BitVec.ofNat 64 (blkAt c.a l b).coords.length
  rbx : reg m .rbx = off (sidePtr c l) (40 * b)
  rsi : reg m .rsi = BitVec.ofNat 64 (sideBlks c.a l).length
  const : BytesAt m.dmem (bf c.m0 2080) (sideBeta s.beta l).toBytes

/-- **The first `i` coordinates of block `b` are in its terms**, whose buffer is `tb`. -/
structure TrmAt (l b i : Nat) (tb : BitVec 64 × Nat) (m : MachineData) : Prop where
  blk : BlkK c F s sp lines cols buf T l b (vb 48 tb) m
  w32 : FW c m 32 (off (sidePtr c l) (40 * b)).toNat
  w144 : FW c m 144 (64 * l)
  terms : TermsAt m.dmem (bf c.m0 1392) tb.1 (termsOf c.a s l b i).1
  cap : UsizeAt m.dmem (bf c.m0 1392) tb.2
  const : BytesAt m.dmem (bf c.m0 2080) (termsOf c.a s l b i).2.toBytes

/-- **The head of coordinate `i`** (directive 1105). R13 is its weight, R14 the coordinate, R15 the bytes of those left. -/
structure CrdAt (l b i : Nat) (tb : BitVec 64 × Nat) (m : MachineData) : Prop where
  trm : TrmAt c F s sp lines cols buf T l b i tb m
  range : i < (blkAt c.a l b).coords.length
  rbx : reg m .rbx = BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 i
  r13 : reg m .r13 = off (F.sideW l) (24 * i)
  r14 : reg m .r14 = off (coordPtr c l b) (32 * i)
  r15 : reg m .r15 = BitVec.ofNat 64 (32 * ((blkAt c.a l b).coords.length - i))

/-- **All terms of block `b` are made** (directive 1138). -/
structure TrmEnd (l b : Nat) (tb : BitVec 64 × Nat) (m : MachineData) : Prop where
  trm : TrmAt c F s sp lines cols buf T l b (blkAt c.a l b).coords.length tb m
  rax : reg m .rax = bf c.m0 (1296 + 32 * l)

end

end

public section

/-- The words of an element in memory. -/
theorem wd_at {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) {t : Nat} (ht : t < 3) : WordAt d (off a (8 * t)) 8 (wdOf d a t).toNat := by
  refine wn ⟨fun i hi ↦ ?_, rfl⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * t + i) (by rw [NativeProver.Transcript.length_toBytes]; show _ < 24; omega)]
  rfl

/-- An element from its words. -/
theorem wd_moved {d d' : DataMem} {a a' : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) (w : ∀ t < 3, WordAt d' (off a' (8 * t)) 8 (wdOf d a t).toNat) : BytesAt d' a' x.toBytes :=
  (moved_words (n := 24) fun t ht ↦ ⟨_, wd_at h (by omega), w t (by omega)⟩).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h

/-- Element `i` of a list of them. -/
theorem es_get {d : DataMem} : ∀ {xs : List E} {p : BitVec 64} {i : Nat} (h : i < xs.length), BytesAt d p (xs.flatMap E.toBytes) → BytesAt d (off p (24 * i)) xs[i].toBytes
  | x :: xs, p, 0, _, h => fun j hj ↦ by
    rw [Nat.mul_zero, off_zero, h j (by rw [List.flatMap_cons, List.length_append]; exact Nat.lt_add_right _ hj)]
    simp only [List.flatMap_cons, List.getElem_cons_zero]
    exact congrArg some (List.getElem_append_left hj)
  | x :: xs, p, i + 1, hi, h => by
    have hl : x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes x
    have := es_get (xs := xs) (p := off p 24) (i := i) (Nat.lt_of_succ_lt_succ hi) fun j hj ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (24 + j) (by rw [List.flatMap_cons, List.length_append, hl]; omega)]
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by omega)]
      simp only [hl, Nat.add_sub_cancel_left]
    rwa [off_add, show 24 + 24 * i = 24 * (i + 1) by omega] at this

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l b i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}
  {X X' : List (BitVec 64 × Nat)}

omit [Host] in
theorem offs_len (a : BalanceArgs) (hl : l < 3) : (sideLay a l).offsets.length = (sideBlks a l).length := match l, hl with
  | 0, _ => ProverAsm.Bus.X64.Balance.offsets_len _
  | 1, _ => ProverAsm.Bus.X64.Balance.offsets_len _
  | 2, _ => ProverAsm.Bus.X64.Balance.offsets_len _

omit [Host] in
/-- **The entry of block `b` in the layout's offsets**: where it is, in a held block, and its word. -/
theorem off_entry {own : List (BitVec 64 × Nat)} (hl : l < 3) (hw : Words0 c F m) (hb : b < (sideBlks c.a l).length) (ho : ∀ x ∈ F.blocks c.a, x ∈ own) :
    PartOf own (off (F.offs l) (8 * b), 8) ∧ WordAt m.dmem (off (F.offs l) (8 * b)) 8 (BitVec.ofNat 64 ((sideLay c.a l).offsets.getD b 0)).toNat ∧ FW c m (1304 + 32 * l) (F.offs l).toNat ∧ FW c m (1312 + 32 * l) (sideBlks c.a l).length := by
  obtain ⟨⟨⟨cap, -, h1, h2, -⟩, -⟩, -, h3⟩ := hw.offs l hl
  have hlen := offs_len c.a hl
  rw [bf_off] at h1 h2
  rw [show 1296 + 32 * l + 8 = 1304 + 32 * l by omega] at h1
  rw [show 1296 + 32 * l + 16 = 1312 + 32 * l by omega] at h2
  refine ⟨⟨Nat.zero_lt_succ 7, (F.offs l, 8 * (sideBlks c.a l).length), ho _ ?_, 8 * b, rfl, by simp only; omega⟩, ?_, ProverAsm.Bus.X64.wordAt_of_usizeAt h1, ProverAsm.Bus.X64.wordAt_of_usizeAt h2⟩
  · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, ?_⟩))
    exact vb_mem (b := (F.offs l, (sideBlks c.a l).length)) (by simp only; omega)
  · have := h3.2 b (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact un this

omit [Host] in
/-- **A step keeps the side's words.** -/
theorem SideK.keep {L : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} (h : SideK c F s l m) (hs : Stay c L own m m') (hc : (clear L 64 && clear L 104 && clear L 232 && clear L 1136 24) = true) : SideK c F s l m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨hs.fw h.w64 hc.1.1.1 (by decide), hs.fw h.w104 hc.1.1.2 (by decide), hs.fw h.w232 hc.1.2 (by decide), (hs.eqs (n := 24) hc.2 (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.beta⟩

/-- **A walk that keeps the blocks' words**, with other blocks `X'` beside. -/
theorem BlkK.keep {L : List (Nat × Nat)} (C : BltLib k Sr c s0) (h : BlkK c F s sp lines cols buf T l b X m) (hb : Body c σ' lines (bltOwn c F cols buf T (front c.a s l b).length X') 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length []) m m') (hc : (bltClear L && clear L 1112 24 && (clear L 64 && clear L 104 && clear L 232 && clear L 1136 24) && clear L 96 && clear L 160) = true)
    (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp) : BlkK c F s sp lines cols buf T l b X' m' := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  exact ⟨h.blt.keep C.entry hb ⟨hs.fr, hs.own.sub own_nil⟩ hc.1.1.1, h.side.keep hs hc.1.1.2, h.range, hs.fw h.w96 hc.1.2 (by decide), hs.fw h.w160 hc.2 (by decide), h12.trans h.r12, hbp.trans h.rbp⟩

omit [Host] in
theorem own_blocks {n : Nat} : ∀ x ∈ F.blocks c.a, x ∈ bltOwn c F cols buf T n X := fun _ hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)

/-- The two ways in which the code makes the address of entry `b` of a table of elements of `n` bytes. -/
theorem entry_al {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {x y r n b : Nat} {p q : BitVec 64} (hx : g x = p) (hy : g y = BitVec.ofNat 64 b) (hr : (A.envAt k g d).base r = q) (e : q = off p (n * b)) :
    ∀ w ∈ entryAl x y r n, w.1.eval (A.envAt k g d) = (A.envAt k g d).base w.2.1 + BitVec.ofInt 64 w.2.2 := fun w hw ↦ by
  have e1 : (Sym.bin .mul .W64 (.var y) (.lit n)).eval (A.envAt k g d) = BitVec.ofNat 64 (n * b) := by
    simp only [Sym.eval, env_vars, hy, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have hb : (A.envAt k g d).base r + BitVec.ofInt 64 0 = p + BitVec.ofNat 64 (n * b) := by rw [hr, e]; exact BitVec.add_zero _
  simp only [entryAl, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine Eq.trans ?_ hb.symm
    simp only [Sym.eval] at e1 ⊢
    rw [e1, env_vars, hx, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
  · refine Eq.trans ?_ hb.symm
    simp only [Sym.eval] at e1 ⊢
    rw [e1, env_vars, hx, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, BitVec.add_comm]

/-- A pointer to the frame, before the walk is known. -/
theorem frP_ev {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {o : Nat} (h : (A.envAt k g d).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8)) : (frP o).eval (A.envAt k g d) = bf c.m0 o := by
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast, h]
  exact ProverAsm.Whir.Open.frame_slot (n := 64) o

/-- **The head of block `b`** (1065 to 1084): it is in the side, it ends in it, and it has few coordinates. -/
theorem blk_head (C : BltLib k Sr c s0) (hl : l < 3) (h : BlkAt c F s sp lines cols buf T l b st.data) (hpc : st.pc = Host.addrOf (k + 1065)) (hs : Reaches s0 st)
    (cont : ∀ st2, BlkB c F s sp lines cols buf T l b st2.data → st2.pc = Host.addrOf (k + 1084) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l b).length []) 0 st.data := hB.body
  have hr := h.range
  have hn := side_len hE.call.inputs.bounded hl
  have hκ := blk_kappa_le hE.call.inputs.bounded hl hr
  have hco := coords_le hE.call.inputs.bounded hl hr
  have hle := offs_le c.a hl hr
  have hlt := sumK_lt hE.call.inputs.bounded hl
  have hlen : lensN c.a s (l + 1) l = sumK c.a l (sideBlks c.a l).length := by rw [lensN, ite_eq_left (Nat.lt_succ_self l), lenOf_eq _ _ hl, ite_eq_right (by omega)]
  have h2 := Nat.two_pow_pos (blkAt c.a l b).kappa
  obtain ⟨P, w0, w1, w2⟩ := off_entry (b := b) hl hB.words0 hr (own := bltOwn c F cols buf T (front c.a s l b).length []) own_blocks
  obtain ⟨-, d16, d24, -⟩ := blk_data hE hl hr (fun q hq ↦ hb.inputs hE hq)
  have hsn := blk_seen hE hb (by omega) hl (o := 40 * b) (n := 40) (by decide) (by omega)
  have wl := h.blt.lens l hl
  rw [hlen] at wl
  have hq : ∀ t < 3, FW c st.data (1136 + 8 * t) (wdOf st.data.dmem (bf c.m0 1136) t).toNat := fun t ht ↦ by
    have := wd_at h.side.beta ht
    rwa [bf_off] at this
  have q0 := hq 0 (by decide)
  have q1 := hq 1 (by decide)
  have q2 := hq 2 (by decide)
  have W : Walk k c _ _ _ _ (bkA l) _ _ := walkC (i := 1065) (ret := 0) (rsN := [(18, 40), (19, 8)]) (vs := [off (sidePtr c l) (40 * b), off (F.offs l) (8 * b), BitVec.ofNat 64 b, F.offs l, BitVec.ofNat 64 (sideBlks c.a l).length, BitVec.ofNat 64 (sumK c.a l (sideBlks c.a l).length), wdOf st.data.dmem (bf c.m0 1136) 0, wdOf st.data.dmem (bf c.m0 1136) 1, wdOf st.data.dmem (bf c.m0 1136) 2, BitVec.ofNat 64 (blkAt c.a l b).coords.length, BitVec.ofNat 64 (blkAt c.a l b).kappa, BitVec.ofNat 64 ((sideLay c.a l).offsets.getD b 0)])
    (regs := [(.r15, frP (1296 + 32 * l)), (.rbp, .var 20), (.rbx, .ptr 1 0), (.r9, .lit 192153584101141162), (.r10, .lit 1), (.r14, .lit l)])
    (words := [Whir.Rec.Kit.fw (1304 + 32 * l) (.var 21), Whir.Rec.Kit.fw (1312 + 32 * l) (.var 22), Whir.Rec.Kit.fw (1112 + 8 * l) (.var 23), Whir.Rec.Kit.fw 1136 (.var 24), Whir.Rec.Kit.fw 1144 (.var 25), Whir.Rec.Kit.fw 1152 (.var 26), ⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, .var 28⟩, ⟨2, 0, 8, .var 29⟩]) (al := entryAl 21 20 2 8) (os := [1136, 2080]) (ls := []) (vr := [])
    hE C.placed (by omega) hb hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr hsn.seen
      · obtain rfl := List.mem_singleton.mp hr
        exact .inl P)
    (List.pairwise_pair.mpr (hsn.apart (fun b hx ↦ (ProverAsm.Whir.Open.own_live hb.call hx).2.1) P))
    ⟨h.r15.trans (frP_ev rfl).symm, rv h.rbp, h.rbx.trans (BitVec.add_zero _).symm, h.r9.trans lit_eval.symm, h.r10.trans lit_eval.symm, h.r14.trans lit_eval.symm, trivial⟩
    ⟨⟨rfl, by show 8 ≤ 1304 + 32 * l + 8 + 8 * 0; omega, Nat.zero_le _, wv w1⟩, ⟨rfl, by show 8 ≤ 1312 + 32 * l + 8 + 8 * 0; omega, Nat.zero_le _, wv (wn w2)⟩, ⟨rfl, by show 8 ≤ 1112 + 8 * l + 8 + 8 * 0; omega, Nat.zero_le _, wv (wn wl)⟩,
      ⟨rfl, by decide, Nat.zero_le _, wv q0⟩, ⟨rfl, by decide, Nat.zero_le _, wv q1⟩, ⟨rfl, by decide, Nat.zero_le _, wv q2⟩,
      ⟨rfl, by decide, (by decide : 1 ≤ 2), wv (un d16)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 2), wv (un d24)⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv (by rw [show adr c _ 2 0 = off (F.offs l) (8 * b) from off_zero _]; exact w0)⟩, trivial⟩
    (by
      refine entry_al (p := F.offs l) (q := off (F.offs l) (8 * b)) (b := b) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · rfl) (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  generalize hv : [off (sidePtr c l) (40 * b), off (F.offs l) (8 * b), BitVec.ofNat 64 b, F.offs l, BitVec.ofNat 64 (sideBlks c.a l).length, BitVec.ofNat 64 (sumK c.a l (sideBlks c.a l).length), wdOf st.data.dmem (bf c.m0 1136) 0, wdOf st.data.dmem (bf c.m0 1136) 1, wdOf st.data.dmem (bf c.m0 1136) 2, BitVec.ofNat 64 (blkAt c.a l b).coords.length, BitVec.ofNat 64 (blkAt c.a l b).kappa, BitVec.ofNat 64 ((sideLay c.a l).offsets.getD b 0)] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval ((bkA l).envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v20 := v (j := 20) (x := BitVec.ofNat 64 b) (by rw [← hv]; rfl)
  have v22 := v (j := 22) (x := BitVec.ofNat 64 (sideBlks c.a l).length) (by rw [← hv]; rfl)
  have v23 := v (j := 23) (x := BitVec.ofNat 64 (sumK c.a l (sideBlks c.a l).length)) (by rw [← hv]; rfl)
  have v27 := v (j := 27) (x := BitVec.ofNat 64 (blkAt c.a l b).coords.length) (by rw [← hv]; rfl)
  have v29 := v (j := 29) (x := BitVec.ofNat 64 ((sideLay c.a l).offsets.getD b 0)) (by rw [← hv]; rfl)
  have ee : endS.eval ((bkA l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 ((sideLay c.a l).offsets.getD b 0 + 2 ^ (blkAt c.a l b).kappa) := by
    rw [endS, plus_eval, pwD_eval (n := (blkAt c.a l b).kappa) (by rw [← hv]; rfl) hκ, v29, ← BitVec.ofNat_add]
  refine W.go (bkA_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  have noGt : ∀ {x y : Sym} {i j : Nat}, x.eval ((bkA l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 i → y.eval ((bkA l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 j → i ≤ j → j < 2 ^ 64 → ¬ has (gtC x y) true lf = true := fun hx hy hij hj h ↦ by
    have h := has_eval h hll.2.1
    simp only [gtC, SBool.eval, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h1 := lt_false h.1
    have h2 := eq_false h.2
    rw [hx, hy, nat64 (by omega), nat64 hj] at h1
    rw [hx, hy] at h2
    exact h2 (by rw [show _ = _ from Nat.le_antisymm hij (Nat.not_lt.mp h1)])
  simp only [bkALf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ((h1 | h1) | h1) | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, w96⟩, w160⟩, c0⟩, c1⟩, c2⟩
  · have := ge_true (has_eval h1 hll.2.1)
    rw [v20, v22, nat64 (by omega), nat64 (by omega)] at this
    exact absurd hr this
  · exact absurd h1 (noGt ee v23 hle (by omega))
  · exact absurd h1 (noGt v27 lit_eval (by omega) (by decide))
  · obtain ⟨b2, t2, r2⟩ := W.still hll l2 (by decide)
    have g : ∀ {o : Nat} {x : Sym} {y : BitVec 64}, frIs (bkA l) o x lf = true → x.eval ((bkA l).envAt k (pG c.m0 vs) st.data) = y → FW c st2.data o y.toNat := fun h e ↦ by
      have := W.word hll h (by omega) (Nat.zero_le _)
      rw [e] at this
      exact this
    have cw : ∀ t < 3, WordAt st2.data.dmem (off (bf c.m0 2080) (8 * t)) 8 (wdOf st.data.dmem (bf c.m0 1136) t).toNat := fun t ht ↦ by
      rw [bf_off]
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · exact g c0 (v (by rw [← hv]; rfl))
      · exact g c1 (v (by rw [← hv]; rfl))
      · exact g c2 (v (by rw [← hv]; rfl))
    refine cont st2 ⟨⟨h.blt.walked C b2 t2 (by decide), h.side.keep t2 (by decide), hr, uwF (g w96 lit_eval) (by omega), uwF (g w160 lit_eval) (by decide), (r2 _ (by simp)).trans h.r12, (regIs_eval hll l6).trans v20⟩, (r2 _ (by simp)).trans h.r11, (regIs_eval hll l4).trans v27, ?_, (regIs_eval hll l3).trans v22, wd_moved h.side.beta cw⟩ (at_pc hll (beq_iff_eq.mp l1)) hs2
    rw [regIs_eval hll l5]
    refine (W.ptr0 (i := 0)).trans ?_
    subst hv
    rfl

omit [Host] in
/-- `32 n`, as the code computes it. -/
private theorem shl5 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, h]
  simp [low, ext, Width.bits, Nat.shiftLeft_eq]
  omega

omit [Host] in
theorem bltOwn_add {n : Nat} : (bltOwn c F cols buf T n X).Perm (X ++ bltOwn c F cols buf T n []) := by
  unfold bltOwn
  rw [List.append_nil, ← List.append_assoc, ← List.append_assoc]
  rw [List.append_assoc (c.a.ps.heap.blocks ++ F.blocks c.a)]
  exact List.perm_append_comm

omit [Host] in
/-- A block with no term yet. -/
theorem terms_nil {tb : BitVec 64 × Nat} (h0 : FW c m 1392 tb.2) (h1 : FW c m 1400 tb.1.toNat) (h2 : FW c m 1408 0) (hc : tb.2 < 2 ^ 63) (hp : tb.1 ≠ 0 ∧ tb.1.toNat % 8 = 0) : TermsAt m.dmem (bf c.m0 1392) tb.1 #[] ∧ UsizeAt m.dmem (bf c.m0 1392) tb.2 := by
  have h := vecOf_words (b := tb) h0 h1 h2 (Nat.zero_le _) hc hp
  exact ⟨⟨h.1, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, h.2⟩

/-- **The buffer of block `b`'s terms** (1084 to 1105 or 1138), or a refused allocation. -/
theorem blk_alloc (C : BltLib k Sr c s0) (hl : l < 3) (h : BlkB c F s sp lines cols buf T l b st.data) (hpc : st.pc = Host.addrOf (k + 1084)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (next : ∀ tb st2, CrdAt c F s sp lines cols buf T l b 0 tb st2.data → st2.pc = Host.addrOf (k + 1105) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (done : ∀ tb st2, TrmEnd c F s sp lines cols buf T l b tb st2.data → st2.pc = Host.addrOf (k + 1138) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.blk.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l b).length []) 0 st.data := hB.body
  have hr := h.blk.range
  have hn := side_len hE.call.inputs.bounded hl
  have hco := coords_le hE.call.inputs.bounded hl hr
  obtain ⟨n, en⟩ : ∃ n, n = (blkAt c.a l b).coords.length := ⟨_, rfl⟩
  have h15 := h.r15
  rw [← en] at hco h15
  have W : Walk k c _ _ _ _ (bkB l) _ _ := walkG (l := "malloc") (by decide +kernel) (i := 1084) (ret := 1094) (rsN := []) (regs := [(.r15, .var 19), (.r11, .lit (64 * l)), (.rbx, .var 20), (.rsi, .var 21), (.rbp, .var 22)]) (words := [Whir.Rec.Kit.fw 64 (frP (1296 + 32 * l))]) (al := []) (os := [])
    (vs := [gotAddr "malloc", BitVec.ofNat 64 n, off (sidePtr c l) (40 * b), BitVec.ofNat 64 (sideBlks c.a l).length, BitVec.ofNat 64 b]) hE C.placed (by omega) hb hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil
    ⟨rv h15, h.r11.trans lit_eval.symm, rv h.rbx, rv h.rsi, rv h.blk.rbp, trivial⟩ ⟨⟨rfl, (by decide : 8 ≤ 64 + 8 + 8 * 0), Nat.zero_le _, pw h.blk.side.w64 (frP_ev rfl)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  generalize hv : [gotAddr "malloc", BitVec.ofNat 64 n, off (sidePtr c l) (40 * b), BitVec.ofNat 64 (sideBlks c.a l).length, BitVec.ofNat 64 b] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval ((bkB l).envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v19 := v (j := 19) (x := BitVec.ofNat 64 n) (by rw [← hv]; rfl)
  have v20 := v (j := 20) (x := off (sidePtr c l) (40 * b)) (by rw [← hv]; rfl)
  have v21 := v (j := 21) (x := BitVec.ofNat 64 (sideBlks c.a l).length) (by rw [← hv]; rfl)
  have v22 := v (j := 22) (x := BitVec.ofNat 64 b) (by rw [← hv]; rfl)
  refine W.go (bkB_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  have g : ∀ {o : Nat} {x : Sym} {y : BitVec 64}, frIs (bkB l) o x lf = true → x.eval ((bkB l).envAt k (pG c.m0 vs) st.data) = y → FW c st2.data o y.toNat := fun h e ↦ by
    have := W.word hll h (by omega) (Nat.zero_le _)
    rw [e] at this
    exact this
  simp only [bkBLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with (h1 | ⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, w32⟩, w144⟩, w0⟩, w1⟩, w2⟩) | ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, w32⟩, w144⟩
  · have := ge_true (has_eval h1 hll.2.1)
    rw [v22, v21, nat64 (by omega), nat64 (by omega)] at this
    exact absurd hr this
  · obtain ⟨b2, t2, r2⟩ := W.still hll l2 (by decide)
    have hz := of_decide_eq_false (tested_eval l3 hll.2.1)
    rw [v19] at hz
    have hz : n = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 (by omega)] at this
    obtain ⟨T1, T2⟩ := terms_nil (c := c) (m := st2.data) (tb := (8#64, 0)) (uwF (g w0 lit_eval) (by decide)) (uwF (g w1 lit_eval) (by decide)) (uwF (g w2 lit_eval) (by decide)) (by decide) ⟨by decide, by decide⟩
    have k1 := (t2.eqs (o := 2080) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.const
    refine done (8#64, 0) st2 ⟨⟨h.blk.keep C (X' := []) b2 t2 (by decide) (r2 _ (by simp)) ((regIs_eval hll l5).trans (v22.trans h.blk.rbp.symm)), g w32 v20, uwF (g w144 lit_eval) (by omega), ?_, T2, ?_⟩, (regIs_eval hll l4).trans (W.frP _)⟩ (at_pc hll (beq_iff_eq.mp l1)) hs2
    · rw [← en, hz]; exact T1
    · rw [← en, hz]; exact k1
  · obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hll l1 (by decide)
    have hz := of_decide_eq_true (tested_eval l2 hll.2.1)
    rw [v19] at hz
    have hz : 0 < n := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    refine b1.malloc (i := 1093) (n := 48 * n) C.jobs C.malloc hE (by omega) p1 p2 built_mallocs.2.2 (by rw [regIs_eval hll l3, x48_eval v19]; exact nat64 (by omega)) (by omega) hs2 fun σ3 st3 p3 b3 t3 r3 s3 g3 ↦ ?_
    refine alloc_test (i := 1094) bkC_walk hE C.placed (by omega) b3 g3 p3 s3 hR fun st4 p4 nz al b4 t4 r4 a4 s4 ↦ ?_
    generalize hx : reg st3.data .rax = x at nz al b4 t4 a4
    have t14 : Stay c (frOf bkBLim) ((balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length []) st.data st4.data := (t1.more t3 (fun _ h ↦ h) (by decide)).more t4 (sub_cons [_] _) (by decide)
    have rk : ∀ r ∈ [Reg64.r12, .r15, .rbx, .rbp], reg st4.data r = reg st2.data r := fun r hr ↦ (r4 r hr).trans (r3 r (by revert r; decide))
    have f4 : ∀ {o v : Nat}, FW c st2.data o v → o + 8 ≤ 2528 → FW c st4.data o v := fun hw ho ↦ t4.fw (t3.fw hw rfl ho) rfl ho
    have b4' : Body c σ3 lines (bltOwn c F cols buf T (front c.a s l b).length (vb 48 (x, n))) 0 st4.data := b4.perm (by
      rw [show vb 48 (x, n) = [(x, 48 * n)] from vb_pos (by simp only; omega)]
      exact bltOwn_add)
    have K4 := h.blk.keep C b4' t14 (by decide) ((rk _ (by simp)).trans (r1 _ (by simp))) ((rk _ (by simp)).trans ((regIs_eval hll l4).trans (v22.trans h.blk.rbp.symm)))
    -- 1096: the header of the terms
    have hsn := blk_seen hE b4' (by omega) hl (o := 40 * b) (n := 40) (by decide) (by omega)
    have d8 := (blk_data hE hl hr (fun q hq ↦ b4'.inputs hE hq)).1
    have W5 : Walk k c _ _ _ _ bkD _ _ := walkC (i := 1096) (ret := 0) (rsN := [(18, 40)]) (vs := [off (sidePtr c l) (40 * b), x, BitVec.ofNat 64 n, F.sideW l, coordPtr c l b]) (regs := [(.rax, .var 19), (.r15, .var 20), (.rbx, .ptr 1 0)]) (words := [Whir.Rec.Kit.fw 104 (.var 21), ⟨1, 8, 8, .var 22⟩]) (al := []) (os := []) (ls := []) (vr := [])
      hE C.placed (by omega) b4' p4 (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact .inr hsn.seen) (List.pairwise_singleton _ _)
      ⟨rv a4, rv ((rk _ (by simp)).trans ((regIs_eval hll l6).trans v19)), (rk _ (by simp)).trans ((regIs_eval hll l5).trans (v20.trans (BitVec.add_zero _).symm)), trivial⟩
      ⟨⟨rfl, by decide, Nat.zero_le _, wv K4.side.w104⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv (ProverAsm.Bus.X64.wordAt_of_usizeAt d8)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    generalize hv' : [off (sidePtr c l) (40 * b), x, BitVec.ofNat 64 n, F.sideW l, coordPtr c l b] = vs' at W5
    have v' : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs' j = x → (Sym.var j).eval (bkD.envAt k (pG c.m0 vs') st4.data) = x := fun h ↦ var_eval.trans h
    have u19 := v' (j := 19) (x := x) (by rw [← hv']; rfl)
    have u20 := v' (j := 20) (x := BitVec.ofNat 64 n) (by rw [← hv']; rfl)
    have u21 := v' (j := 21) (x := F.sideW l) (by rw [← hv']; rfl)
    have u22 := v' (j := 22) (x := coordPtr c l b) (by rw [← hv']; rfl)
    refine W5.go bkD_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
    simp only [bkDLf, atStill, Bool.and_eq_true] at hlf5
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, w0⟩, w1⟩, w2⟩ := hlf5
    obtain ⟨b5, t5, r5⟩ := W5.still hl5 m2 (by decide)
    have g' : ∀ {o : Nat} {x : Sym} {y : BitVec 64}, frIs bkD o x lf5 = true → x.eval (bkD.envAt k (pG c.m0 vs') st4.data) = y → FW c st5.data o y.toNat := fun h e ↦ by
      have := W5.word hl5 h (by omega) (Nat.zero_le _)
      rw [e] at this
      exact this
    have sub5 : ∀ y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length [], y ∈ (balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l b).length (vb 48 (x, n)) := fun y hy ↦
      (List.mem_cons.mp hy).elim (fun e ↦ e ▸ List.mem_cons_self) fun hy ↦ List.mem_cons_of_mem _ (bltOwn_add.mem_iff.mpr (List.mem_append_right _ hy))
    have t15 := t14.more t5 sub5 (by decide)
    obtain ⟨T1, T2⟩ := terms_nil (c := c) (m := st5.data) (tb := (x, n)) (uwF (g' w0 u20) (by omega)) (g' w1 u19) (uwF (g' w2 lit_eval) (by decide)) (by simp only; omega) ⟨nz, al⟩
    have k1 := (t15.eqs (o := 2080) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.const
    refine next (x, n) st5 ⟨⟨K4.keep C b5 ⟨t5.fr, t5.own.sub sub5⟩ (by decide) (r5 _ (by simp)) (r5 _ (by simp)), t5.fw (f4 (g w32 v20) (by decide)) (by decide) (by decide), t5.fw (f4 (uwF (g w144 lit_eval) (by omega)) (by decide)) (by decide) (by decide), T1, T2, k1⟩, by rw [← en]; exact hz,
      (regIs_eval hl5 m3).trans (lit_eval.trans (BitVec.add_zero _).symm), ?_, ?_, ?_⟩ (at_pc hl5 (beq_iff_eq.mp m1)) hs5
    · rw [Nat.mul_zero, off_zero]; exact (regIs_eval hl5 m4).trans u21
    · rw [Nat.mul_zero, off_zero]; exact (regIs_eval hl5 m5).trans u22
    · rw [← en, regIs_eval hl5 m6]
      simp only [Sym.eval] at u20 ⊢
      rw [u20, shl5]
      rfl

end

#guard_axioms blk_head
#guard_axioms blk_alloc

end

end ProverAsm.Bus.X64.Balance.CutState
