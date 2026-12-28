module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
import ProverAsm.Heavy

/-!
# `slot_slices`' claims: from an initialized slot, and the filling of a new vector

`from35`: the claim from the slot's vector to its return. `fill`: from `malloc`'s return with a new block to the slot that holds it, all
zeros, and on to the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- **The body with the slot initialized**, at directive 35. -/
structure At35 [Host] (x : Ctx) (k : Nat) (p : BitVec 64) (a : Nat → UInt8) (st : MachineState) : Prop extends Body x k 35 st where
  r12 : reg st.data .r12 = x.sl
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.start
  c2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat
  slot : SlotAt x st.data.dmem p a

/-- **The filling of the new vector at `p`**, at directive `i`, with `n` of its bytes zero. -/
structure Fill [Host] (x : Ctx) (k i : Nat) (p : BitVec 64) (n : Nat) (st : MachineState) : Prop extends Body x k i st where
  rbx : reg st.data .rbx = p
  rbp : reg st.data .rbp = BitVec.ofNat 64 x.slots
  r12 : reg st.data .r12 = x.sl
  r13 : reg st.data .r13 = BitVec.ofNat 64 x.slots
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.start
  r15 : reg st.data .r15 = BitVec.ofNat 64 x.len
  c2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat
  sl : Mapped st.data.dmem x.sl 24
  map : Mapped st.data.dmem p x.len
  zero : ∀ i < n, st.data.dmem.get? (p + BitVec.ofNat 64 i) = some 0

end

sym_walk w35 := run code jt cutsE 35 loopS
sym_walk w526 := run code jt cutsE 526 frS
sym_walk w532 := run code jt cutsE 532 (gotS "memset@GOTPCREL")
sym_walk w537 := run code jt cutsE 537 frS
sym_walk w546 := run code jt cutsE 546 frS
sym_walk w549 := run code jt cutsE 549 (gotS "memset@GOTPCREL")
sym_walk w553 := run code jt cutsE 553 fillS

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

theorem Ctx.Ok.slotR (hx : x.Ok) {d : DataMem} (hm : Mapped d x.sl 24) : RegOk x bs d (x.sl, 24) where
  pos := Nat.succ_pos _
  mapped := hm
  noWrap := hx.slot.2.1
  rd i hi := .inr (.inl (hx.slot.2.2 i hi))
  off i hi := hx.wstk _ (hx.slot.2.2 i hi)

omit [Host] in
theorem SlotAt.map {d : DataMem} {p : BitVec 64} {a : Nat → UInt8} (h : SlotAt x d p a) : Mapped d x.sl 24 := fun i hi ↦ by
  have : ∀ {o v : Nat}, WordAt d (x.sl + BitVec.ofNat 64 o) 8 v → ∀ j < 8, (d.get? (x.sl + BitVec.ofNat 64 (o + j))).isSome := fun hw j hj ↦ by
    have := hw.1 j hj
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  by_cases h1 : i < 8
  · simpa using this h.cap i h1
  · by_cases h2 : i < 16
    · have := this h.ptr (i - 8) (by omega)
      rwa [show 8 + (i - 8) = i by omega] at this
    · have := this h.len (i - 16) (by omega)
      rwa [show 16 + (i - 16) = i by omega] at this

/-- **From the initialized slot to the return.** -/
theorem from35 (hx : x.Ok) (hp : Placed code k) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) (hstop : x.stop < 2 ^ 64) {p : BitVec 64}
    (hb : Blk x p bs) {a : Nat → UInt8} {st : MachineState} (h : At35 x k p a st) : Seg x bs (Done x p (runs δ (x.stop - x.start) x.start a)) st := by
  obtain ⟨l8, w8⟩ := hx.litR h.mem.fix (bs := bs) (l := (".LCPI256_8", 47851476196393130#64)) (by decide)
  obtain ⟨l9, w9⟩ := hx.litR h.mem.fix (bs := bs) (l := (".LCPI256_9", 225176545447116#64)) (by decide)
  obtain ⟨l10, w10⟩ := hx.litR h.mem.fix (bs := bs) (l := (".LCPI256_10", 4042322160#64)) (by decide)
  have hr : Regs x bs st.data.dmem [(x.sl, 24), (addrOf ".LCPI256_8", 8), (addrOf ".LCPI256_9", 8), (addrOf ".LCPI256_10", 8)] [1, 2, 3, 4] :=
    .of_ro h.mem.fr (by simpa using ⟨hx.slotR h.slot.map, l8, l9, l10⟩) rfl
  refine hr.walk hx hp w35 (ret := 0) h.pc (match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨frame_known h.rsp, h.r12.trans (ptr0 _).symm, trivial⟩ ⟨rfl, rfl, rfl, trivial⟩ trivial trivial) ⟨trivial, trivial⟩
    ⟨fun st1 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have fr0 : (x.env st.data [(x.sl, 24), (addrOf ".LCPI256_8", 8), (addrOf ".LCPI256_9", 8), (addrOf ".LCPI256_10", 8)] [1, 2, 3, 4] 0).regions[0]? = some (x.B, 5384) := rfl
  have L : AtLoop x k 48 p x.start a st1 := by
    refine ⟨⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df, hr.keep hx h.mem h1 (lim := [(0, 8, 24), (0, 32, 152)]) (by decide +kernel) rfl rfl⟩,
      (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14, h1.regs .r15 (.ptr 0 3312) (by decide +kernel), ?_, ?_,
      hr.word hx h1 (lim := [(0, 8, 40), (0, 48, 152)]) (by decide +kernel) (by decide) rfl h.c2, ?_, h.slot.walk hx hb hr h1 (by decide +kernel)⟩
    · refine LibcWitness.wordAt_of_write h1 fr0 (o := 16) (n := 8) (by decide) (v := .load 1 16 8) (by decide +kernel) ?_
      rw [show (Sym.load 1 16 8).eval _ = _ from ld rfl h.slot.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.small, Nat.mod_eq_of_lt (by simpa using hx.small)]
    · refine LibcWitness.wordAt_of_write h1 fr0 (o := 32) (n := 8) (by decide) (v := .load 1 8 8) (by decide +kernel) ?_
      rw [show (Sym.load 1 8 8).eval _ = p from ldW rfl h.slot.ptr, Nat.mod_eq_of_lt (by have := p.isLt; simpa using this)]
    · have e8 : (Sym.load 2 0 8).eval (x.env st.data [(x.sl, 24), (addrOf ".LCPI256_8", 8), (addrOf ".LCPI256_9", 8), (addrOf ".LCPI256_10", 8)] [1, 2, 3, 4] 0) =
        47851476196393130#64 := ldW rfl (at0 w8)
      have e9 : (Sym.load 3 0 8).eval (x.env st.data [(x.sl, 24), (addrOf ".LCPI256_8", 8), (addrOf ".LCPI256_9", 8), (addrOf ".LCPI256_10", 8)] [1, 2, 3, 4] 0) =
        225176545447116#64 := ldW rfl (at0 w9)
      have e10 : (Sym.load 4 0 8).eval (x.env st.data [(x.sl, 24), (addrOf ".LCPI256_8", 8), (addrOf ".LCPI256_9", 8), (addrOf ".LCPI256_10", 8)] [1, 2, 3, 4] 0) =
        4042322160#64 := ldW rfl (at0 w10)
      intro q hq j hj
      simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact LibcWitness.wordAt_of_write h1 fr0 (o := 56 + 8 * j) (n := 8) (by omega) (v := .load 3 0 8) (by revert j; decide +kernel) (by rw [e9]; decide)
      · exact LibcWitness.wordAt_of_write h1 fr0 (o := 88 + 8 * j) (n := 8) (by omega) (v := .load 2 0 8) (by revert j; decide +kernel) (by rw [e8]; decide)
      · exact LibcWitness.wordAt_of_write h1 fr0 (o := 120 + 8 * j) (n := 8) (by omega) (v := .load 4 0 8) (by revert j; decide +kernel) (by rw [e10]; decide)
  have hlt := hx.lt
  have := loop hx hp task hb hstop (x.stop - x.start - 1) x.start a st1 (by omega) L
  rw [show x.stop - x.start - 1 + 1 = x.stop - x.start by omega] at this
  exact Eventually.monoR this fun _ h ↦ h.imp_right fun h ↦ ⟨(hr.ran hx h1 (lim := [(0, 8, 40), (0, 48, 152)]) (by decide +kernel) rfl).trans h.1, h.2⟩

/-- **A step of the filling keeps the rest of `Fill`**: it changes only bytes of the block and of the stack off the frame's kept words. -/
theorem Fill.step (hx : x.Ok) {p : BitVec 64} {i j n n' : Nat} {st st' : MachineState} (h : Fill x k i p n st)
    (hpc : st'.pc = Host.addrOf (k + j)) (hrsp : rspOf st'.data = x.B + 8#64) (hdf : st'.data.df = false)
    (hregs : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) (hk : Kept st.data.dmem st'.data.dmem)
    (hs : ∀ q, (InRange x.B 5384 q ∧ ¬ InRange x.B 8 q) ∨ x.Fix q ∨ InRange x.sl 24 q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hz : ∀ i < n', st'.data.dmem.get? (p + BitVec.ofNat 64 i) = some 0) : Fill x k j p n' st' := by
  have hfr : ∀ i, 8 ≤ i → i < 5384 → st'.data.dmem.get? (x.B + BitVec.ofNat 64 i) = st.data.dmem.get? (x.B + BitVec.ofNat 64 i) := fun i h1 h2 ↦
    hs _ (.inl ⟨(hx.fr_at h2).2, fun h8 ↦ by
      have := (Sym.inRange_iff (by have := hx.fr_nw; unfold NoWrap at this; omega)).1 h8
      rw [(hx.fr_at h2).1] at this
      omega⟩)
  have w : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 5384 → WordAt st.data.dmem (x.B + BitVec.ofNat 64 o) 8 v → WordAt st'.data.dmem (x.B + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfr _ (by omega) (by omega)
  refine ⟨⟨hpc, hrsp, hdf, ⟨fun i hi ↦ hk _ (h.mem.fr i hi), fun q hq ↦ hk _ (h.mem.stk q hq), fun q hq ↦ (hs q (.inr (.inl hq))).trans (h.mem.fix q hq),
      fun q hq ↦ w ?_ ?_ (h.mem.top q hq), fun i hi ↦ (hfr _ (by omega) (by omega)).trans (h.mem.ret i hi), w (by decide) (by decide) h.mem.stop⟩⟩,
    (hregs _ rfl).trans h.rbx, (hregs _ rfl).trans h.rbp, (hregs _ rfl).trans h.r12, (hregs _ rfl).trans h.r13, (hregs _ rfl).trans h.r14,
    (hregs _ rfl).trans h.r15, w (by decide) (by decide) h.c2, fun i hi ↦ hk _ (h.sl i hi), fun i hi ↦ hk _ (h.map i hi), hz⟩
  · revert q; decide
  · revert q; decide

/-- What a walk of `Fill` that writes only the return address's slot keeps. -/
theorem Fill.walk (hx : x.Ok) {p : BitVec 64} (hb : Blk x p bs) {n : Nat} {st : MachineState} (hn : n ≤ x.len)
    {m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hr : Regs x bs st.data.dmem rs ro) {S : SState}
    (hm : Match (x.env st.data rs ro ret) S m') (hl : writesWithin S [(0, 0, 8)] = true) :
    (∀ q, (InRange x.B 5384 q ∧ ¬ InRange x.B 8 q) ∨ x.Fix q ∨ InRange x.sl 24 q → m'.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ i < n, m'.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i) := by
  have hq : ∀ q, ¬ InRange x.B 8 q → m'.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hr.same hx hm hl fun r hr' b sz hg i _ h2 e ↦ by
    cases List.mem_singleton.mp hr'
    cases hg
    exact hq (e ▸ inRange_ofNat h2 (by decide))
  have h8 : ∀ {q}, InRange x.B 8 q → InRange x.B 5384 q := fun {q} h8 ↦ by
    have hn := hx.fr_nw
    unfold NoWrap at hn
    have := (Sym.inRange_iff (by omega)).1 h8
    exact hx.fr_iff.2 (by omega)
  refine ⟨fun q h' ↦ hq q ?_, fun i hi ↦ hq _ fun h ↦ (hb.off i (by omega)).2.2.2.1 (hx.fr_stk (h8 h))⟩
  rcases h' with h | h | h
  · exact h.2
  · exact fun h' ↦ hx.fix_fr h (h8 h')
  · exact fun h' ↦ (hx.slot_off h).2.1 (hx.fr_stk (h8 h'))

/-- **`memset` fills the vector further**: the call at `st1`, reached from `st`, of `c` bytes from offset `o`, at most the `n` zeros before. -/
theorem Fill.set (hx : x.Ok) {p : BitVec 64} (hb : Blk x p bs) {i j n o c : Nat} {st st1 : MachineState} (h : Fill x k i p n st)
    (hlen : x.len < 2 ^ 64) (ho : o ≤ n) (hc0 : 0 < c) (hc : o + c ≤ x.len) (hran : x.Ran bs st.data.dmem st1.data.dmem)
    (hs : (∀ q, (InRange x.B 5384 q ∧ ¬ InRange x.B 8 q) ∨ x.Fix q ∨ InRange x.sl 24 q → st1.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ i < n, st1.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i))
    (hregs : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r) (hpc : st1.pc = Kraken.label! "memset")
    (hret : retOf st1.data = Host.addrOf (k + j)) (hrsp : rspOf st1.data = x.B) (hdf : st1.data.df = false)
    (hrdi : reg st1.data .rdi = p + BitVec.ofNat 64 o) (hrsi : reg st1.data .rsi = 0) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 c)
    {P : MachineState → Prop} (cont : ∀ st2, Fill x k j p (o + c) st2 → Seg x bs P st2) :
    Eventually (x.tr bs) (fun st2 ↦ x.stp st2 ∨ x.Ran bs st.data.dmem st2.data.dmem ∧ P st2) st1 := by
  have hnw := hb.noWrap
  unfold NoWrap at hnw
  have e : ∀ i, p + BitVec.ofNat 64 o + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (o + i) := fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hot : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have hnw' : NoWrap (p + BitVec.ofNat 64 o) c := by unfold NoWrap; omega
  have hdst : ∀ q, InRange (p + BitVec.ofNat 64 o) c q → ∃ i, i < x.len ∧ q = p + BitVec.ofNat 64 i := fun q hq ↦ by
    have := (Sym.inRange_iff hnw').1 hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
    exact ⟨o + i, by omega, e i⟩
  refine hx.memset hpc hrsp hdf hrdi hrsi (n := c) (by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (fun q hq ↦ hran.2 _ (h.mem.stk q hq))
    (fun i hi ↦ by rw [e]; exact hran.2 _ (h.map _ (by omega))) hnw' ?_ (fun q hq ↦ ?_) fun st2 h1 h2 h3 h4 h5 h6 h7 ↦ ?_
  · refine Classical.byContradiction fun hap ↦ ?_
    obtain ⟨a, ha1, ha2, ha3⟩ := common_of_not_apart hc0 (by decide) hap
    obtain ⟨i, hi, e1⟩ := hdst a ((Sym.inRange_iff hnw').2 ha1)
    refine (hb.off i hi).2.2.2.1 (e1 ▸ hx.fr_stk (hx.fr_iff.2 ?_))
    omega
  · obtain ⟨i, hi, rfl⟩ := hdst q hq
    exact (hb.off i hi).2.1
  · have hsame : ∀ q, ¬ InRange (p + BitVec.ofNat 64 o) c q → ¬ scratch st1.data x.S' q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun q hq hq' ↦ h6 q (not_or.2 ⟨hq, hq'⟩)
    have hran2 : x.Ran bs st1.data.dmem st2.data.dmem := ⟨h6.mono fun q hq ↦ hq.elim
      (fun hq ↦ by obtain ⟨i, hi, rfl⟩ := hdst q hq; exact (hb.off i hi).2.1) fun hq ↦ .inr (.inl (hx.low hrsp hq).1), h7⟩
    refine Eventually.monoR (cont st2 (h.step hx (h1.trans hret) h2 h4 (fun r hr ↦ (h3 r hr).trans (hregs r hr)) (fun q hq ↦ h7 q (hran.2 q hq))
      (fun q hq ↦ (hsame q (fun hd ↦ ?_) fun hd ↦ ?_).trans (hs.1 q hq)) fun i hi ↦ ?_)) fun _ h ↦ h.imp_right fun h ↦ ⟨(hran.trans hran2).trans h.1, h.2⟩
    · obtain ⟨i, hi, rfl⟩ := hdst q hd
      rcases hq with h | h | h
      · exact (hb.off i hi).2.2.2.1 (hx.fr_stk h.1)
      · exact (hb.off i hi).2.2.1 h
      · exact (hb.off i hi).2.2.2.2 h
    · obtain ⟨hl1, hl2⟩ := hx.low hrsp hd
      rcases hq with h | h | h
      · exact hl2 h.1
      · exact (hx.fix q h).1 hl1
      · exact (hx.slot_off h).2.1 hl1
    · have hlow : ¬ scratch st1.data x.S' (p + BitVec.ofNat 64 i) := fun hd ↦ (hb.off i (by omega)).2.2.2.1 (hx.low hrsp hd).1
      by_cases hio : i < o
      · rw [hsame _ (fun hd ↦ ?_) hlow, hs.2 i (by omega)]
        · exact h.zero i (by omega)
        · have := (Sym.inRange_iff hnw').1 hd
          rw [hot, Sym.toNat_add_ofNat p i (by omega)] at this
          omega
      · have := h5 (i - o) (by omega)
        rw [e, show o + (i - o) = i by omega] at this
        exact this hlow

section
omit [Host]
variable [Kraken.Labels] {env : Env}

/-- A comparison of a value with a literal. -/
theorem ult_lit {a : Sym} {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) (e : a.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 a (.lit c)).eval env = decide (n < c) := by
  show BitVec.ult (low .W64 (a.eval env)) (low .W64 (BitVec.ofNat 64 c)) = _
  rw [e, low_W64, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

/-- `testq a, a` found zero. -/
theorem test_zero {a : Sym} (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = true) : a.eval env = 0 := by
  simpa [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] using h

end

omit [Host] in
theorem sub_lit (a : BitVec 64) : BitVec.ofNat 64 18446744073709548544 + a = a - 3072#64 := by bv_omega

omit [Host] in
theorem sub_lit' (p a : BitVec 64) : BitVec.ofNat 64 18446744073709548544 + (p + a) = p + (a - 3072#64) := by bv_omega

omit [Host] in
/-- `3072` times the count, as the code computes it. -/
theorem len_eq (n : Nat) :
    (BitVec.ofNat 64 n <<< 10 + BitVec.ofNat 64 n <<< 10 * 2#64) = BitVec.ofNat 64 (3072 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The new vector goes into the slot**, and the claim goes on to its return. -/
theorem fill553 (hx : x.Ok) (hp : Placed code k) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) (hstop : x.stop < 2 ^ 64) {p : BitVec 64}
    (hb : Blk x p bs) {st : MachineState} (h : Fill x k 553 p x.len st) :
    Seg x bs (Done x p (runs δ (x.stop - x.start) x.start fun _ ↦ 0)) st := by
  have hr : Regs x bs st.data.dmem [(x.sl, 24)] [] := by
    refine ⟨h.mem.fr, by simpa using hx.slotR h.sl, List.not_mem_nil, fun i r hi ↦ .inr ?_⟩
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hi
    have hi0 : i = 0 := by simpa using hl
    subst hi0
    cases e
    refine ⟨fun j hj ↦ ⟨.inl (hx.slot.2.2 j hj), (hx.slot_off (inRange_ofNat hj (by decide))).2.2⟩, fun j r' hj hr' ↦ ?_⟩
    have := (List.getElem?_eq_some_iff.1 hr').1
    simp only [List.length_cons, List.length_nil] at this
    omega
  refine hr.walk hx hp w553 (ret := 0) h.pc (match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, h.r12.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial) ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ ?_, fun st1 ⟨_, c1, _⟩ ↦ ?_, trivial⟩
  · have hm := hr.keep hx h.mem h1 (lim := [(1, 0, 24)]) (by decide +kernel) rfl rfl
    have r1 : (x.env st.data [(x.sl, 24)] [] 0).regions[1]? = some (x.sl, 24) := rfl
    have hsl : SlotAt x st1.data.dmem p fun _ ↦ 0 := by
      refine ⟨?_, ?_, ?_, fun i hi ↦ ?_⟩
      · refine LibcWitness.wordAt_of_write h1 r1 (o := 0) (n := 8) (by decide) (v := .reg .rbp) (by decide +kernel) ?_
        rw [show (Sym.reg .rbp).eval (x.env st.data [(x.sl, 24)] [] 0) = _ from h.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.small, Nat.mod_eq_of_lt (by simpa using hx.small)]
      · refine LibcWitness.wordAt_of_write h1 r1 (o := 8) (n := 8) (by decide) (v := .reg .rbx) (by decide +kernel) ?_
        rw [show (Sym.reg .rbx).eval (x.env st.data [(x.sl, 24)] [] 0) = p from h.rbx, Nat.mod_eq_of_lt (by have := p.isLt; simpa using this)]
      · refine LibcWitness.wordAt_of_write h1 r1 (o := 16) (n := 8) (by decide) (v := .reg .r13) (by decide +kernel) ?_
        rw [show (Sym.reg .r13).eval (x.env st.data [(x.sl, 24)] [] 0) = _ from h.r13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.small, Nat.mod_eq_of_lt (by simpa using hx.small)]
      · refine (hr.same hx h1 (lim := [(1, 0, 24)]) (by decide +kernel) fun r hr' b sz hg j _ h2 e ↦ ?_).trans (h.zero i hi)
        cases List.mem_singleton.mp hr'
        cases hg
        exact (hb.off i hi).2.2.2.2 (e ▸ inRange_ofNat h2 (by decide))
    have hc2 : WordAt st1.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat := h.c2.of_agree fun i hi ↦
      hr.same hx h1 (lim := [(1, 0, 24)]) (by decide +kernel) fun r hr' b sz hg j _ h2 e ↦ by
        cases List.mem_singleton.mp hr'
        cases hg
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
        exact (hx.slot_off (inRange_ofNat h2 (by decide))).2.1 (e ▸ hx.fr_stk (hx.fr_at (i := 40 + i) (by omega)).2)
    exact Eventually.monoR (from35 hx hp task hstop hb ⟨⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans h.df, hm⟩, (h1.regs .r12 (.ptr 1 0) (by decide +kernel)).trans (ptr0 _),
      (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans h.r14, hc2, hsl⟩) fun _ h ↦ h.imp_right fun h ↦
        ⟨(hr.ran hx h1 (lim := [(1, 0, 24)]) (by decide +kernel) rfl).trans h.1, h.2⟩
  · exfalso
    have e1 : (Sym.reg .r14).eval (x.env st.data [(x.sl, 24)] [] 0) = BitVec.ofNat 64 x.start := h.r14
    have e2 : (Sym.load 0 24 8).eval (x.env st.data [(x.sl, 24)] [] 0) = BitVec.ofNat 64 x.stop := ld rfl h.mem.stop
    have : BitVec.ult (BitVec.ofNat 64 x.start) (BitVec.ofNat 64 x.stop) = false := by
      have := c1.1
      simp only [SBool.eval, e1, e2, CmpOp.apply, low_W64] at this
      exact this
    have hlt := hx.lt
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop, Nat.mod_eq_of_lt (by omega)] at this
    exact this hlt

/-- The regions of a call of `memset` through the GOT. -/
theorem Fill.gotR (hx : x.Ok) {p : BitVec 64} {i n : Nat} {st : MachineState} (h : Fill x k i p n st) {ret : BitVec 64} :
    Regs x bs st.data.dmem [(gotAddr "memset", 8)] [1] ∧
      Match (x.env st.data [(gotAddr "memset", 8)] [1] ret) (gotS "memset@GOTPCREL") st.data ∧
      Int64.ofBitVec ((Sym.load 1 0 8).eval (x.env st.data [(gotAddr "memset", 8)] [1] ret)) = Kraken.label! "memset" := by
  obtain ⟨g1, g2⟩ := hx.gotR h.mem.fix (bs := bs) (l := "memset") (by decide) (by decide)
  have hl : gotLabel "memset" = "memset@GOTPCREL" := by decide
  refine ⟨.of_ro h.mem.fr (by simpa using g1) rfl, match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩
    ⟨by rw [← hl]; rfl, trivial⟩ trivial trivial, ?_⟩
  rw [show (Sym.load 1 0 8).eval _ = (Kraken.label! "memset").toBitVec from ldW rfl (at0 g2)]
  exact Int64.ofBitVec_toBitVec _

/-- **The last sum's zeros**, from directive 549. -/
theorem fill549 (hx : x.Ok) (hp : Placed code k) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) (hstop : x.stop < 2 ^ 64) {p : BitVec 64}
    (hb : Blk x p bs) (hsm : x.slots < 3002399751580331) {st : MachineState} (h : Fill x k 549 p (x.len - 3072) st) (hrdi : reg st.data .rdi = p + BitVec.ofNat 64 (x.len - 3072)) :
    Seg x bs (Done x p (runs δ (x.stop - x.start) x.start fun _ ↦ 0)) st := by
  have hpos := hx.pos
  have hle : x.len = 3072 * x.slots := rfl
  obtain ⟨hr, hm, hl⟩ := h.gotR hx (bs := bs) (ret := (Host.addrOf (k + 553)).toBitVec)
  refine hr.walk hx hp w549 h.pc hm ⟨rfl, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  refine h.set hx hb (o := x.len - 3072) (c := 3072) (by omega) (Nat.le_refl _) (by decide) (by omega) (hr.ran hx h1 (lim := [(0, 0, 8)]) (by decide +kernel) rfl)
    (Fill.walk hx hb (by omega) hr h1 (by decide +kernel)) (fun r hr ↦ ?_) (h3.1.trans hl) h3.2 ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.df.trans h.df)
    ((h1.regs .rdi (.reg .rdi) (by decide +kernel)).trans hrdi) (h1.regs .rsi (.lit 0) (by decide +kernel)) (h1.regs .rdx (.lit 3072) (by decide +kernel)) fun st2 h2 ↦ ?_
  · obtain ⟨q, hq, rfl⟩ := saved_mem r hr
    exact h1.regs q.2 (.reg q.2) (by revert q; decide +kernel)
  · rw [show x.len - 3072 + 3072 = x.len by omega] at h2
    exact fill553 hx hp task hstop hb h2

/-- **The filling, from `malloc`'s return.** -/
theorem fill526 (hx : x.Ok) (hp : Placed code k) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) (hstop : x.stop < 2 ^ 64) {p : BitVec 64}
    (hb : Blk x p bs) (hsm : x.slots < 3002399751580331) {st : MachineState} (h : Body x k 526 st) (hp0 : p ≠ 0) (rax : reg st.data .rax = p)
    (r12 : reg st.data .r12 = x.sl) (r13 : reg st.data .r13 = BitVec.ofNat 64 x.slots) (r14 : reg st.data .r14 = BitVec.ofNat 64 x.start)
    (r15 : reg st.data .r15 = BitVec.ofNat 64 x.len) (c2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat)
    (hsl : Mapped st.data.dmem x.sl 24) (hmap : Mapped st.data.dmem p x.len) :
    Seg x bs (Done x p (runs δ (x.stop - x.start) x.start fun _ ↦ 0)) st := by
  have hpos := hx.pos
  have hle : x.len = 3072 * x.slots := rfl
  have hr := h.frame (bs := bs)
  have F : ∀ {i : Nat} {S : SState} {st1 : MachineState}, Match (x.env st.data [] [] 0) S st1.data → writesWithin S [] = true →
      S.reg .rsp = some (.ptr 0 8) → S.reg .rbx = some (.reg .rax) → S.reg .rbp = some (.reg .r13) → S.reg .r12 = some (.reg .r12) →
      S.reg .r13 = some (.reg .r13) → S.reg .r14 = some (.reg .r14) → S.reg .r15 = some (.reg .r15) → st1.pc = Host.addrOf (k + i) →
      Fill x k i p 0 st1 := fun h1 hl a1 a2 a3 a4 a5 a6 a7 h3 ↦
    ⟨⟨h3, h1.regs _ _ a1, h1.df.trans h.df, hr.keep hx h.mem h1 hl rfl rfl⟩, (h1.regs _ _ a2).trans rax, (h1.regs _ _ a3).trans r13,
      (h1.regs _ _ a4).trans r12, (h1.regs _ _ a5).trans r13, (h1.regs _ _ a6).trans r14, (h1.regs _ _ a7).trans r15,
      hr.word hx h1 hl (by decide) rfl c2, fun i hi ↦ h1.kept_ro (hr.wf hx) _ (hsl i hi), fun i hi ↦ h1.kept_ro (hr.wf hx) _ (hmap i hi),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  refine hr.walk hx hp w526 (ret := 0) h.pc h.frMatch ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, c1, _⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ ?_,
    fun st1 ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · exact absurd (rax.symm.trans (test_zero c1.1)) hp0
  · have f := F h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h3
    have h1s : x.slots = 1 := by
      have := of_decide_eq_true ((ult_lit (env := x.env st.data [] [] 0) (a := .reg .r13) hx.small (by decide) r13).symm.trans c1.1)
      omega
    have hr1 := f.toBody.frame (bs := bs)
    refine hr1.walk hx hp w546 (ret := 0) f.pc f.toBody.frMatch ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨_, c2, _⟩ ↦ ?_, fun st2 ⟨h2, _, h4⟩ ↦ ?_, trivial⟩
    · exact absurd ((f.r13.trans (by rw [h1s])).symm.trans (test_zero c2.1) : BitVec.ofNat 64 1 = 0) (by decide)
    · have w := Fill.walk hx hb (Nat.zero_le _) hr1 h2 (by decide +kernel)
      have hran := (hr.ran hx h1 (lim := []) (by decide +kernel) rfl).trans (hr1.ran hx h2 (lim := []) (by decide +kernel) rfl)
      have f2 : Fill x k 549 p (x.len - 3072) st2 := f.step hx h4 (h2.regs .rsp (.ptr 0 8) (by decide +kernel)) (h2.df.trans f.df) (fun r hr ↦ by
        obtain ⟨q, hq, rfl⟩ := saved_mem r hr
        exact h2.regs q.2 (.reg q.2) (by revert q; decide +kernel)) (h2.kept_ro (hr1.wf hx)) w.1 fun i hi ↦ absurd hi (by omega)
      refine Eventually.monoR (fill549 hx hp task hstop hb hsm f2 ?_) fun _ h ↦ h.imp_right fun h ↦ ⟨hran.trans h.1, h.2⟩
      rw [show x.len - 3072 = 0 by omega]
      exact ((h2.regs .rdi (.reg .rbx) (by decide +kernel)).trans f.rbx).trans (BitVec.add_zero _).symm
  · have f := F h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h3
    have h2s : 2 ≤ x.slots := by
      have := of_decide_eq_false ((ult_lit (env := x.env st.data [] [] 0) (a := .reg .r13) hx.small (by decide) r13).symm.trans c1.1)
      omega
    obtain ⟨hr1, hm, hl⟩ := f.gotR hx (bs := bs) (ret := (Host.addrOf (k + 537)).toBitVec)
    have e3 : BitVec.ofNat 64 x.len - 3072#64 = BitVec.ofNat 64 (x.len - 3072) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine hr1.walk hx hp w532 f.pc hm ⟨rfl, trivial⟩ ⟨fun st2 ⟨h2, _, h4⟩ ↦ ?_, trivial⟩
    have hran := (hr.ran hx h1 (lim := []) (by decide +kernel) rfl).trans (hr1.ran hx h2 (lim := [(0, 0, 8)]) (by decide +kernel) rfl)
    refine Eventually.monoR (f.set hx hb (P := Done x p (runs δ (x.stop - x.start) x.start fun _ ↦ 0)) (o := 0) (c := x.len - 3072) (by omega) (Nat.le_refl _) (by omega) (by omega)
      (hr1.ran hx h2 (lim := [(0, 0, 8)]) (by decide +kernel) rfl)
      (Fill.walk hx hb (Nat.zero_le _) hr1 h2 (by decide +kernel)) (fun r hr ↦ ?_) (h4.1.trans hl) h4.2 ((h2.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h2.df.trans f.df)
      (((h2.regs .rdi (.reg .rbx) (by decide +kernel)).trans f.rbx).trans (BitVec.add_zero _).symm) (h2.regs .rsi (.lit 0) (by decide +kernel)) ?_ fun st3 h5 ↦ ?_)
      fun _ h ↦ h.imp_right fun h ↦ ⟨(hr.ran hx h1 (lim := []) (by decide +kernel) rfl).trans h.1, h.2⟩
    · obtain ⟨q, hq, rfl⟩ := saved_mem r hr
      exact h2.regs q.2 (.reg q.2) (by revert q; decide +kernel)
    · refine (h2.regs .rdx (.bin .add .W64 (.reg .r15) (.lit 18446744073709548544)) (by decide +kernel)).trans ?_
      have e : (x.env st1.data [(gotAddr "memset", 8)] [1] (Host.addrOf (k + 537)).toBitVec).regs .r15 = BitVec.ofNat 64 x.len := f.r15
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e]
      exact (BitVec.add_comm _ _).trans ((sub_lit _).trans e3)
    · rw [Nat.zero_add] at h5
      have hr3 := h5.toBody.frame (bs := bs)
      refine hr3.walk hx hp w537 (ret := 0) h5.pc h5.toBody.frMatch ⟨trivial, trivial⟩ ⟨fun st4 ⟨h6, _, h7⟩ ↦ ?_, trivial⟩
      have w := Fill.walk hx hb (n := x.len - 3072) (by omega) hr3 h6 (by decide +kernel)
      have f4 : Fill x k 549 p (x.len - 3072) st4 := h5.step hx h7 (h6.regs .rsp (.ptr 0 8) (by decide +kernel)) (h6.df.trans h5.df) (fun r hr ↦ by
        obtain ⟨q, hq, rfl⟩ := saved_mem r hr
        exact h6.regs q.2 (.reg q.2) (by revert q; decide +kernel)) (h6.kept_ro (hr3.wf hx)) w.1 fun i hi ↦ (w.2 i hi).trans (h5.zero i hi)
      refine Eventually.monoR (fill549 hx hp task hstop hb hsm f4 ?_) fun _ h ↦ h.imp_right fun h ↦
        ⟨(hr3.ran hx h6 (lim := []) (by decide +kernel) rfl).trans h.1, h.2⟩
      refine (h6.regs .rdi (.bin .add .W64 (.lit 18446744073709548544) (.bin .add .W64 (.reg .rbx) (.reg .r15))) (by decide +kernel)).trans ?_
      have e : (x.env st3.data [] [] 0).regs .r15 = BitVec.ofNat 64 x.len := h5.r15
      have e' : (x.env st3.data [] [] 0).regs .rbx = p := h5.rbx
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e, e']
      exact (sub_lit' _ _).trans (by rw [e3])

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
