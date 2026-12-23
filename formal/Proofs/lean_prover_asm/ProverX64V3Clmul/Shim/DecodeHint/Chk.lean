module

public import ProverX64V3Clmul.Shim.DecodeHint.Leaf
public import ProverX64V3Clmul.Shim.DecodeHint.Hint
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`: the check of the unused words

At `chk` (`.LBB18_61`'s test of a word, directive `290`) the hint is built in registers
(`fldsOf`), R9 the offset `8 j` of the next word to check, the words from `2 + used` to `j` zero
(`ChkP`). Its walk (`wChk`): the last word zero, the hint stored and the return (`chk_ret`);
another word zero, `chk` again (`chk_next`); a word not zero, the status `BAD_INPUT` and the jump
through `.LJTI18_1` on the tag to the hint's free (`chk_jump`, `ErrP`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn handed_kept)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre DecodeHintPost StatusRHintAt recWords)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At eval_eqn toNat_trunc32 eval_orhl_lo eval_orhl_hi
  eval_lohi_lo eval_lohi_hi)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wChk := run code (jumpTable code) cuts chk.i chk.S

/-- The hint's words in `chk`'s ghosts. -/
def fldsOf (g : Nat → BitVec 64) : Flds :=
  ⟨(g 27).toNat, (g 21).toNat % 2 ^ 32, (g 22).toNat % 2 ^ 32, (g 23).toNat % 2 ^ 32,
    (g 24).toNat % 2 ^ 32, (g 25).toNat % 2 ^ 32, (g 20).toNat, (g 30).toNat⟩

/-- The slice of sizes at `arm` in `d`: `rest` left, past the sizes used. -/
def ArmAt (m0 : MachineData) (arms rest : List Nat) (d : DataMem) : Prop :=
  fieldOf d (reg m0 .r8) 1 = rest.length ∧
    fieldOf d (reg m0 .r8) 0 = (fieldOf m0.dmem (reg m0 .r8) 0 + 8 * (arms.length - rest.length)) % 2 ^ 64

/-- The hint's block: live, handed out. -/
def BlkOk (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (f : Flds) : Prop :=
  σ1.live = blkOf f ++ σ0.live ∧ ∀ b ∈ blkOf f, Handed S σ0 σ1 (fun _ ↦ False) m0 d b.1 b.2

/-- **At `chk`**: the runtime at `σ1`; the match on the kind gave the hint `h`, using `used` words,
on the answers `orc`; R9 at word `j`, the words from `2 + used` before it zero; the hint's words in
the registers (`fldsOf`), its buffers in memory, its block live. -/
def ChkP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1 orc h used rest j, RtAt rt σ0 m0 [] σ1 d ∧ NoGift σ0 σ1 m0 ∧
    Consumes (armPart (recOf (w m0)) names arms) orc (.ok (h, used, rest)) ∧
    (g 26).toNat = 8 * j ∧ 2 + used ≤ j ∧ j < 11 ∧ (∀ i, 2 + used ≤ i → i < j → w m0 i = 0) ∧
    (g 27).toNat < 16 ∧ (g 22).toNat < 2 ^ 32 ∧ HintAt (fldsOf g) d.dmem h ∧
    BlkOk S σ0 σ1 m0 d (fldsOf g) ∧ ArmAt m0 arms rest d.dmem

/-- `.LJTI18_1`'s targets' directives, by tag. -/
def jt1At : List Nat := [543, 543, 543, 543, 300, 543, 300, 300, 543, 543, 543, 543, 543, 543, 543, 514]

/-- **At a free of the hint** (`jE t`): the status `BAD_INPUT` at `out`, the runtime at `σ1`, the
hint's block live, `t` its tag's target. -/
def ErrP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1 orc, RtAt rt σ0 m0 [] σ1 d ∧ NoGift σ0 σ1 m0 ∧
    Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc (.error badInput) ∧
    StatusRHintAt d.dmem (reg m0 .rdi) (.error badInput) ∧ (g 27).toNat < 16 ∧ (g 22).toNat < 2 ^ 32 ∧
    jt1At[(g 27).toNat]? = some t ∧ BlkOk S σ0 σ1 m0 d (fldsOf g)

end

public section

/-! ## Arithmetic -/

theorem hi32_lt (x : BitVec 64) : x.toNat / 2 ^ 32 < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact x.isLt)

theorem add_small [Kraken.Labels] (x : BitVec 64) (n : Nat) (h : x.toNat + n < 2 ^ 32) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat + n := by
  show (ext .W64 (low .W64 x + low .W64 (BitVec.ofNat 64 n))).toNat = _
  rw [low_W64, low_W64, ext_W64, toNat_add_ofNat _ _ (Nat.lt_trans h (Nat.pow_lt_pow_right
    (by decide) (by decide)))]

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

/-! ## Memory a leaf keeps -/

/-- A byte a leaf writing only `out`'s first `n` bytes wrote is one of them. -/
theorem inLim_out1 {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {ex : List (BitVec 64 × Nat)}
    (hreg : (c.envAt k g d).regions = regs8 m0 ++ ex) {n : Nat} {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(1, 0, n)] a) :
    (reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + n := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hreg] at hb
  simp only [regs8, frameRs, objAddrs, List.map_cons, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨by simpa using h1, h2⟩

/-- **A byte off `out` is kept** by a leaf that writes only `out`'s first `n ≤ 40` bytes. -/
theorem kept_off_out {c : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    {ex : List (BitVec 64 × Nat)} (hwf : (c.envAt k g st.data).WFRo)
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {n : Nat}
    (hw : writesWithin Sy [(1, 0, n)] = true) {a : BitVec 64}
    (ha : ¬ ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + n)) :
    st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ ha (inLim_out1 hreg h)

/-- `out`'s bytes are the function's. -/
theorem out_ent (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {a : BitVec 64}
    (h : (reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 40) :
    Ent σ0 S frameSize m0 [] a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact (regs8_ent hpre hS (reg m0 .rdi, 40) (by simp [regs8, frameRs, objAddrs])).2 i hi

/-- A block a call handed out is apart from `out`. -/
theorem blk_off_out (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {σ1 : RtState}
    {d : MachineData} {b : BitVec 64 × Nat} (hb : Handed S σ0 σ1 (fun _ ↦ False) m0 d b.1 b.2)
    {i : Nat} (hi : i < b.2) {n : Nat} (hn : n ≤ 40) :
    ¬ ((reg m0 .rdi).toNat ≤ (b.1 + BitVec.ofNat 64 i).toNat ∧
      (b.1 + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + n) := fun h ↦ by
  have he := out_ent hpre hS ⟨h.1, by omega⟩
  rcases (hb.2.2 i hi).1 with h1 | h1 | h1
  · exact he.2 (.inl h1)
  · have := he.1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this
  · exact h1

/-- `arm`'s bytes are apart from `out`. -/
theorem arm_off_out (hpre : DecodeHintPre rt S σ0 names arms m0) {i : Nat} (hi : i < 16) :
    ¬ ((reg m0 .rdi).toNat ≤ (reg m0 .r8 + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .r8 + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + 40) := fun h ↦ by
  have hob := hpre.1.2.2.1 (reg m0 .r8, 16) (by simp [objAddrs])
  have hap : Apart (reg m0 .rdi) 40 (reg m0 .r8) 16 := by
    have := hpre.1.2.2.2
    simp only [objAddrs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq] at this
    exact this.1
  have hnw : (reg m0 .r8).toNat + 16 ≤ 2 ^ 64 := hob.2.1
  unfold Apart at hap
  rw [toNat_add_ofNat _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hnw)] at h
  omega

omit [Host] in
/-- **The arm slice in memory that agrees on it.** -/
theorem ArmAt.congr {rest : List Nat} {d d' : DataMem} (h : ArmAt m0 arms rest d)
    (he : Agree d d' (reg m0 .r8) 16) : ArmAt m0 arms rest d' := by
  obtain ⟨h1, h0⟩ := h
  refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h0⟩
  · exact (he.sub (k := 8) (m := 8) (by decide)).word
  · exact (he.sub (k := 0) (m := 8) (by decide)).word

end

end ProverX64V3Clmul.Shim.DecodeHint
