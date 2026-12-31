module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Fold
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `quad_sums`' loop over a run's positions (x86-64)

`InnerInv A F a c t fb idx j acc d`: the machine at `.LRoundAdd_33` (directive 289) of run `idx`
after `j` iterations: the frame at `fb`; RAX `4 j`, R11 `16 - j`; the twelve row bases where the
outer loop put them (`rowBaseV`); the model's words in the rows, weights and constants; the
broadcast constants; accumulator `m`'s words `acc m` and their polynomial the model's sum after
`4 j` positions of the run (`cur`).

- `inner_ok`, `lanes_ok`: from the invariant, `inner_step`'s and `pairV_toNat`'s hypotheses;
- `inv_step`: an iteration keeps the invariant, `j` one more;
- `inner_loop`: from `j < 16` the machine reaches the outer latch (653) with `j = 16`, the frame
  changed only in `innerScratch`, the registers but RAX, R11, RDX, R13, R14 kept.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt wordAt_of_byteOf wordOf_lt)

@[expose] public section

/-- The word at frame offset `o`, from RSP. -/
def slotV (d : MachineData) (o : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d.dmem (reg d .rsp + BitVec.ofNat 64 o) 8)

/-- Row base `i` (`rowBases`'s values): the weights' split constants at frame `152`, `144`, `136`,
the constants (RSI), the rows' `T1` entries (RDI, R8, RBX, R15), their `T2` entries (RCX, R12, R9,
R10). -/
def rowBaseV (d : MachineData) : Nat → BitVec 64
  | 0 => slotV d 152
  | 1 => slotV d 144
  | 2 => slotV d 136
  | 3 => reg d .rsi
  | 4 => reg d .rdi
  | 5 => reg d .r8
  | 6 => reg d .rbx
  | 7 => reg d .r15
  | 8 => reg d .rcx
  | 9 => reg d .r12
  | 10 => reg d .r9
  | _ => reg d .r10

/-- The iteration's row regions: the bases plus RAX's words. -/
def rbOf (d : MachineData) (i : Nat) : BitVec 64 :=
  rowBaseV d i + reg d .rax * BitVec.ofNat 64 8

/-- `quad_sums`' sums after the first `idx` runs and `4 j` positions of run `idx`. -/
def cur (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (idx j : ℕ) : Fin 8 → ℕ → ℕ :=
  qsRun F a c t idx (4 * j) (qsRuns F a c t idx)

/-- **At `.LRoundAdd_33`**, run `idx`, `j` iterations done, the accumulators' words `acc`. -/
structure InnerInv (A : Args) (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ)
    (fb : BitVec 64) (idx j : ℕ) (acc : ℕ → ℕ → Ymm) (d : MachineData) : Prop where
  idxLt : idx < 25
  jLe : j ≤ 16
  rsp : reg d .rsp = fb
  al : fb.toNat % 32 = 0
  fMap : Mapped d.dmem fb frameLocals
  fNw : NoWrap fb frameLocals
  rax : reg d .rax = BitVec.ofNat 64 (4 * j)
  r11 : reg d .r11 = BitVec.ofNat 64 (16 - j)
  spr : ∀ k < 3, rowBaseV d k = A.wp + BitVec.ofNat 64 (8 * (3 * k * width + 64 * idx))
  cr : rowBaseV d 3 = A.cp + BitVec.ofNat 64 (8 * (64 * idx))
  t1r : ∀ i : Fin 4, rowBaseV d (4 + i) = A.tp i + BitVec.ofNat 64 (8 * (roundSources idx).1)
  t2r : ∀ i : Fin 4, rowBaseV d (8 + i) = A.tp i + BitVec.ofNat 64 (8 * (roundSources idx).2)
  wa : WordsAt d.dmem A.wp (9 * width) a
  wc : WordsAt d.dmem A.cp (3 * width) c
  wt : ∀ i, WordsAt d.dmem (A.tp i) (3 * width) (t i)
  apW : Apart fb frameLocals A.wp (8 * (9 * width))
  apC : Apart fb frameLocals A.cp (8 * (3 * width))
  apT : ∀ i, Apart fb frameLocals (A.tp i) (8 * (3 * width))
  b2 : ∀ q < 4, WordAt d.dmem (fb + BitVec.ofNat 64 (b2Off + 8 * q)) 8 (F.barrett 2)
  md : ∀ k < 3, ∀ q < 4, WordAt d.dmem (fb + BitVec.ofNat 64 (mdOff k + 8 * q)) 8 (F.modulus k)
  wb : F.barrett 2 < 2 ^ 64
  wm : ∀ k < 3, F.modulus k < 2 ^ 64
  accW : ∀ m < 8, ∀ tt < 5, ∀ w : Fin 4,
    WordAt d.dmem (fb + BitVec.ofNat 64 (accOff m tt w)) 8 (acc m tt w).toNat
  accP : ∀ m : Fin 8, accPoly (acc m) = wordsAt 6 (cur F a c t idx j m) x
  wcur : ∀ m, Words 6 (cur F a c t idx j m)

end

public section

/-! ## Addresses -/

theorem addr3 (b : BitVec 64) (u y z w : ℕ) (h : u + y * 8 + z = w) :
    b + BitVec.ofNat 64 u + BitVec.ofNat 64 y * BitVec.ofNat 64 8 + BitVec.ofNat 64 z =
      b + BitVec.ofNat 64 w := by
  rw [BitVec.ofNat_mul_ofNat, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    BitVec.ofNat_add_ofNat]
  congr 2
  omega

/-- The `src` sources stay inside a row. -/
theorem src_le {idx : ℕ} (h : idx < 25) :
    (roundSources idx).1 + 64 ≤ width ∧ (roundSources idx).2 + 64 ≤ width := by
  simp only [roundSources, LeanVM.Protocol.Verifier.keccakAlong, width,
    LeanVM.Protocol.Verifier.keccakBits] at h ⊢
  omega

/-- The words of a region are `u64`s. -/
theorem words_of_wordsAt {d : DataMem} {b : BitVec 64} {n : ℕ} {f : ℕ → ℕ} (h : WordsAt d b n f) :
    Words n f := fun q hq ↦ (h.2 q hq).2 ▸ wordOf_lt d _

/-- A word-aligned part of a region is mapped. -/
theorem WordsAt.mapped {d : DataMem} {b : BitVec 64} {n : ℕ} {f : ℕ → ℕ} (h : WordsAt d b n f)
    {s len : ℕ} (hs : s % 8 = 0) (hl : s + len ≤ 8 * n) : Mapped d (b + BitVec.ofNat 64 s) len := by
  intro i hi
  have h1 := (h.2 ((s + i) / 8) (by omega)).1 ((s + i) % 8) (by omega)
  rw [addr_add] at h1 ⊢
  rwa [show 8 * ((s + i) / 8) + (s + i) % 8 = s + i by omega] at h1

/-- A part of a region does not wrap. -/
theorem noWrap_sub {b : BitVec 64} {n s len : ℕ} (h : NoWrap b n) (h0 : 0 < len) (hl : s + len ≤ n) :
    NoWrap (b + BitVec.ofNat 64 s) len := by
  unfold NoWrap at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A part of a region apart from the frame is apart from it. -/
theorem apart_sub {f b : BitVec 64} {nf n s len : ℕ} (h : Apart f nf b n) (hnw : NoWrap b n) (h0 : 0 < len)
    (hl : s + len ≤ n) : Apart f nf (b + BitVec.ofNat 64 s) len := by
  unfold NoWrap at hnw
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte apart from the frame is none of `innerScratch`'s. -/
theorem not_scratch_apart {fb b : BitVec 64} {n i : ℕ} (hf : NoWrap fb frameLocals)
    (hnw : NoWrap b n) (h : Apart fb frameLocals b n) (hi : i < n) :
    ¬ innerScratch fb (b + BitVec.ofNat 64 i) := by
  rintro ⟨o, -, ho, -, -, he⟩
  unfold NoWrap at hf hnw
  unfold Apart at h
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- The frame's bytes below `160`, of the sources and of the broadcast constants are none of
`innerScratch`'s. -/
theorem not_scratch_frame {fb : BitVec 64} {o : ℕ} (hf : NoWrap fb frameLocals)
    (ho : o < frameLocals) (hr : o < 160 ∨ (656 ≤ o ∧ o < 1056) ∨ (4192 ≤ o ∧ o < 4320)) :
    ¬ innerScratch fb (fb + BitVec.ofNat 64 o) := by
  rintro ⟨o', h1, h2, h3, h4, he⟩
  unfold NoWrap at hf
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A region's words survive a change outside it. -/
theorem WordsAt.keep {d d' : DataMem} {b : BitVec 64} {n : ℕ} {f : ℕ → ℕ} (h : WordsAt d b n f)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X) (hx : ∀ i < 8 * n, ¬ X (b + BitVec.ofNat 64 i)) :
    WordsAt d' b n f :=
  ⟨h.1, fun q hq ↦ (h.2 q hq).of_agree fun i hi ↦ by
    rw [addr_add]; exact hs _ (hx _ (by omega))⟩

/-- A word survives a change outside it. -/
theorem wordAt_keep {d d' : DataMem} {b : BitVec 64} {v : ℕ} (h : WordAt d b 8 v)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X) (hx : ∀ i < 8, ¬ X (b + BitVec.ofNat 64 i)) :
    WordAt d' b 8 v :=
  h.of_agree fun i hi ↦ hs _ (hx i hi)

/-- A frame word at `o` not in `innerScratch` survives an iteration. -/
theorem wordAt_keepF {d d' : DataMem} {fb : BitVec 64} {o v : ℕ} (hf : NoWrap fb frameLocals)
    (h : WordAt d (fb + BitVec.ofNat 64 o) 8 v) (hs : SameOutside d d' (innerScratch fb))
    (ho : o + 8 ≤ frameLocals)
    (hr : o + 8 ≤ 160 ∨ (656 ≤ o ∧ o + 8 ≤ 1056) ∨ (4192 ≤ o ∧ o + 8 ≤ 4320)) :
    WordAt d' (fb + BitVec.ofNat 64 o) 8 v :=
  wordAt_keep h hs fun i hi ↦ by
    rw [addr_add]; exact not_scratch_frame hf (by omega) (by omega)

/-! ## The environment -/

variable [Kraken.Labels]

theorem innerEnv_load0 {d : MachineData} {rb : ℕ → BitVec 64} {o v : ℕ}
    (h : WordAt d.dmem (reg d .rsp + BitVec.ofNat 64 o) 8 v) :
    (innerEnv d rb).load 0 o 8 = BitVec.ofNat 64 v :=
  load_of_wordAt (by rw [innerEnv_base0]; exact h)

theorem innerEnv_load {d : MachineData} {rb : ℕ → BitVec 64} {i o v : ℕ} (hi : i < 12)
    (h : WordAt d.dmem (rb i + BitVec.ofNat 64 o) 8 v) :
    (innerEnv d rb).load (i + 1) o 8 = BitVec.ofNat 64 v :=
  load_of_wordAt (by rw [innerEnv_base hi]; exact h)

theorem slotV_eq {d : MachineData} {rb : ℕ → BitVec 64} {o : ℕ}
    (hm : Mapped d.dmem (reg d .rsp + BitVec.ofNat 64 o) 8) :
    (innerEnv d rb).load 0 o 8 = slotV d o :=
  innerEnv_load0 ⟨hm, rfl⟩

omit [Kraken.Labels] in
theorem ofNat_toNat64 (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable {A : Args} {F : PowerField} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {fb : BitVec 64}
  {idx j : ℕ} {acc : ℕ → ℕ → Ymm} {d : MachineData}

omit [Kraken.Labels] in
theorem InnerInv.slotMap (I : InnerInv A F a c t fb idx j acc d) {o : ℕ} (ho : o + 8 ≤ frameLocals) :
    Mapped d.dmem (reg d .rsp + BitVec.ofNat 64 o) 8 := by
  rw [I.rsp]
  intro i hi
  rw [addr_add]
  exact I.fMap _ (by omega)

omit [Kraken.Labels] in
/-- Each row region is a part of its array. -/
theorem inner_regs_of (I : InnerInv A F a c t fb idx j acc d) (hj : j < 16) :
    ∀ i < 12, ∃ (b : BitVec 64) (n s : ℕ) (f : ℕ → ℕ), WordsAt d.dmem b n f ∧
      Apart fb frameLocals b (8 * n) ∧ s % 8 = 0 ∧ s + rowBytes ≤ 8 * n ∧ rbOf d i = b + BitVec.ofNat 64 s ∧
      ((b = A.wp ∧ n = 9 * width) ∨ (b = A.cp ∧ n = 3 * width) ∨ ∃ tt : Fin 4, b = A.tp tt ∧ n = 3 * width) := by
  have hw := width_eq
  have := I.idxLt
  have := src_le I.idxLt
  have hrax : reg d .rax * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (4 * j)) := by
    rw [I.rax, BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  intro i hi
  have hb : ∀ {b : BitVec 64} {u : ℕ}, rowBaseV d i = b + BitVec.ofNat 64 u →
      rbOf d i = b + BitVec.ofNat 64 (u + 8 * (4 * j)) := fun h ↦ by
    rw [rbOf, h, hrax, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  interval_cases i
  · exact ⟨_, _, _, _, I.wa, I.apW, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.spr 0 (by omega)), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, _, _, I.wa, I.apW, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.spr 1 (by omega)), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, _, _, I.wa, I.apW, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.spr 2 (by omega)), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, _, _, I.wc, I.apC, by omega, by rw [hw]; unfold rowBytes; omega, hb I.cr, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 0, I.apT 0, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t1r 0), .inr (.inr ⟨0, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 1, I.apT 1, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t1r 1), .inr (.inr ⟨1, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 2, I.apT 2, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t1r 2), .inr (.inr ⟨2, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 3, I.apT 3, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t1r 3), .inr (.inr ⟨3, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 0, I.apT 0, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t2r 0), .inr (.inr ⟨0, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 1, I.apT 1, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t2r 1), .inr (.inr ⟨1, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 2, I.apT 2, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t2r 2), .inr (.inr ⟨2, rfl, rfl⟩)⟩
  · exact ⟨_, _, _, _, I.wt 3, I.apT 3, by omega, by rw [hw]; unfold rowBytes; omega, hb (I.t2r 3), .inr (.inr ⟨3, rfl, rfl⟩)⟩

/-- **`inner_step`'s hypotheses** from the invariant. -/
theorem inner_ok (I : InnerInv A F a c t fb idx j acc d) (hj : j < 16) : InnerOk d (rbOf d) := by
  have hreg := inner_regs_of I hj
  refine ⟨by rw [I.rsp]; exact I.al, by rw [I.rsp]; exact I.fMap, by rw [I.rsp]; exact I.fNw,
    fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨b, n, s, f, hW, -, hs8, hl, he, -⟩ := hreg i hi
    rw [he]; exact hW.mapped hs8 hl
  · obtain ⟨b, n, s, f, hW, -, -, hl, he, -⟩ := hreg i hi
    rw [he]; exact noWrap_sub hW.1 (by decide) hl
  · obtain ⟨b, n, s, f, hW, hA, -, hl, he, -⟩ := hreg i hi
    rw [he, I.rsp]; exact apart_sub hA hW.1 (by decide) hl
  · have hmul : (mkBin .mul .W64 (.reg .rax) (.lit 8)).eval (innerEnv d (rbOf d)) =
        reg d .rax * BitVec.ofNat 64 8 := by
      simp only [eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have h152 : (Sym.load 0 152 8).eval (innerEnv d (rbOf d)) = slotV d 152 :=
      slotV_eq (I.slotMap (by decide))
    have h144 : (Sym.load 0 144 8).eval (innerEnv d (rbOf d)) = slotV d 144 :=
      slotV_eq (I.slotMap (by decide))
    have h136 : (Sym.load 0 136 8).eval (innerEnv d (rbOf d)) = slotV d 136 :=
      slotV_eq (I.slotMap (by decide))
    interval_cases i <;>
      simp only [ixS, eval_mkAdd64, hmul, rowBases, List.getD_cons_zero, List.getD_cons_succ,
        h152, h144, h136] <;>
      (try simp only [Sym.eval]) <;> rfl

/-- **The iteration's loads are the model's words**, positions from `64 idx + 4 j`. -/
theorem lanes_ok (I : InnerInv A F a c t fb idx j acc d) (hj : j < 16) :
    LanesOk (innerEnv d (rbOf d)) F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
      ((roundSources idx).2 + 4 * j) := by
  have hw := width_eq
  have hidx := I.idxLt
  have hs := src_le I.idxLt
  have hrax : reg d .rax * BitVec.ofNat 64 8 = BitVec.ofNat 64 (4 * j) * BitVec.ofNat 64 8 := by
    rw [I.rax]
  have hrsp := I.rsp
  refine ⟨fun q hq ↦ ?_, fun k hk q hq ↦ ?_, fun i k hk q hq ↦ ?_, fun i k hk q hq ↦ ?_,
    fun k hk m hm q hq ↦ ?_, fun k hk q hq ↦ ?_, I.wb, I.wm, fun i ↦ words_of_wordsAt (I.wt i),
    words_of_wordsAt I.wa, words_of_wordsAt I.wc, by rw [hw]; omega, by rw [hw]; omega,
    by rw [hw]; omega⟩
  · show (innerEnv d (rbOf d)).load 0 (b2Off + 16 * (q / 2)) 8 = _
    refine innerEnv_load0 ?_
    rw [hrsp, show b2Off + 16 * (q / 2) = b2Off + 8 * (2 * (q / 2)) by ring]
    exact I.b2 _ (by omega)
  · show (innerEnv d (rbOf d)).load 0 (mdOff k + 16 * (q / 2)) 8 = _
    refine innerEnv_load0 ?_
    rw [hrsp, show mdOff k + 16 * (q / 2) = mdOff k + 8 * (2 * (q / 2)) by ring]
    exact I.md k hk _ (by omega)
  · show (innerEnv d (rbOf d)).load (5 + i) (12800 * k + 8 * q) 8 = _
    rw [show 5 + (i : ℕ) = (4 + i) + 1 by omega]
    refine innerEnv_load (by omega) ?_
    rw [rbOf, I.t1r i, hrax, addr3 _ _ _ _ (8 * (k * width + ((roundSources idx).1 + 4 * j + q)))
      (by rw [hw]; ring)]
    exact (I.wt i).2 _ (by rw [hw] at hs ⊢; nlinarith)
  · show (innerEnv d (rbOf d)).load (9 + i) (12800 * k + 8 * q) 8 = _
    rw [show 9 + (i : ℕ) = (8 + i) + 1 by omega]
    refine innerEnv_load (by omega) ?_
    rw [rbOf, I.t2r i, hrax, addr3 _ _ _ _ (8 * (k * width + ((roundSources idx).2 + 4 * j + q)))
      (by rw [hw]; ring)]
    exact (I.wt i).2 _ (by rw [hw] at hs ⊢; nlinarith)
  · show (innerEnv d (rbOf d)).load (1 + k) (12800 * m + 8 * q) 8 = _
    rw [show 1 + k = k + 1 by omega]
    refine innerEnv_load (by omega) ?_
    rw [rbOf, I.spr k hk, hrax,
      addr3 _ _ _ _ (8 * (3 * k * width + (m * width + (64 * idx + 4 * j + q)))) (by rw [hw]; ring)]
    exact I.wa.2 _ (by rw [hw]; nlinarith)
  · show (innerEnv d (rbOf d)).load 4 (12800 * k + 8 * q) 8 = _
    refine innerEnv_load (i := 3) (by omega) ?_
    rw [rbOf, I.cr, hrax, addr3 _ _ _ _ (8 * (k * width + (64 * idx + 4 * j + q))) (by rw [hw]; ring)]
    exact I.wc.2 _ (by rw [hw]; nlinarith)

/-! ## Confinement -/

/-- The bytes the inner loop reads and writes are within `Rd` and `Wr`. -/
structure InnerConf (Rd Wr : BitVec 64 → Prop) (A : Args) (fb : BitVec 64) : Prop where
  fr : ∀ i < frameLocals, Rd (fb + BitVec.ofNat 64 i) ∧ Wr (fb + BitVec.ofNat 64 i)
  wp : ∀ i < 8 * (9 * width), Rd (A.wp + BitVec.ofNat 64 i)
  cp : ∀ i < 8 * (3 * width), Rd (A.cp + BitVec.ofNat 64 i)
  tp : ∀ t : Fin 4, ∀ i < 8 * (3 * width), Rd (A.tp t + BitVec.ofNat 64 i)

theorem inner_in (I : InnerInv A F a c t fb idx j acc d) (hj : j < 16) {Rd Wr : BitVec 64 → Prop}
    (hc : InnerConf Rd Wr A fb) : EnvIn Rd Wr (innerEnv d (rbOf d)) := by
  have hreg := inner_regs_of I hj
  intro r b n hb i hi
  rw [innerEnv_regions] at hb
  split_ifs at hb with h0 h1
  · cases hb
    rw [I.rsp]
    exact ⟨(hc.fr i hi).1, fun _ ↦ (hc.fr i hi).2⟩
  · cases hb
    obtain ⟨b, n, s, f, -, -, -, hl, he, hR⟩ := hreg (r - 1) (by omega)
    refine ⟨?_, fun hn ↦ absurd (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hn⟩
    rw [he, addr_add]
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨tt, rfl, rfl⟩
    · exact hc.wp _ (by omega)
    · exact hc.cp _ (by omega)
    · exact hc.tp tt _ (by omega)

end

/-! ## An iteration -/

public section

variable [Host] {k : Nat} {A : Args} {F : PowerField} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {fb : BitVec 64}
  {idx j : ℕ} {acc : ℕ → ℕ → Ymm} {d : MachineData}

omit [Host] in
theorem ofNat_r11 {j : ℕ} (hj : j < 16) :
    BitVec.ofNat 64 (16 - j) - 1#64 = BitVec.ofNat 64 (16 - (j + 1)) := by
  rw [show 16 - j = (16 - (j + 1)) + 1 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]

omit [Host] in
theorem ofNat_small_eq_zero {n : ℕ} (hn : n ≤ 16) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn (by norm_num))] at this
  · rintro rfl; rfl

/-- **An iteration keeps the invariant**, the accumulators' words now `accAfter`'s. -/
theorem inv_step (I : InnerInv A F a c t fb idx j acc d) (hj : j < 16) {st' : MachineState}
    (P : InnerPost k d (rbOf d) st') :
    InnerInv A F a c t fb idx (j + 1)
      (fun m tt w ↦ if m < 8 ∧ tt < 5 then accAfter (innerEnv d (rbOf d)) m tt w else acc m tt w)
      st'.data := by
  have hf := I.fNw
  have H := lanes_ok I hj
  have hsame : SameOutside d.dmem st'.data.dmem (innerScratch fb) := by
    rw [← I.rsp]; exact P.same
  have hreg := P.regs
  have hrsp : reg st'.data .rsp = reg d .rsp := hreg .rsp (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hslot : ∀ o, o + 8 ≤ 160 → slotV st'.data o = slotV d o := fun o ho ↦ by
    have he : ∀ i < 8, st'.data.dmem.get? (reg d .rsp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.dmem.get? (reg d .rsp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [I.rsp, addr_add]
      exact hsame _ (not_scratch_frame hf (by unfold frameLocals; omega) (by omega))
    unfold slotV
    rw [hrsp, wordOf_congr he]
  have hrow : ∀ i < 12, rowBaseV st'.data i = rowBaseV d i := by
    intro i hi
    interval_cases i
    · exact hslot 152 (by decide)
    · exact hslot 144 (by decide)
    · exact hslot 136 (by decide)
    · exact hreg .rsi (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .rdi (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .r8 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .rbx (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .r15 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .rcx (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .r12 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .r9 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hreg .r10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrows : ∀ {b : BitVec 64} {n : ℕ} {f : ℕ → ℕ}, WordsAt d.dmem b n f →
      Apart fb frameLocals b (8 * n) → WordsAt st'.data.dmem b n f := fun hW hA ↦
    hW.keep hsame fun i hi ↦ not_scratch_apart hf hW.1 hA hi
  -- The accumulators.
  have hacc0 : ∀ m : Fin 8, ∀ tt < 5, ∀ w : Fin 4,
      acc m tt w = (innerEnv d (rbOf d)).load 0 (accOff m tt w) 8 := fun m tt htt w ↦ by
    rw [innerEnv_load0 (by rw [I.rsp]; exact I.accW m m.isLt tt htt w), ofNat_toNat64]
  have hcur : cur F a c t idx (j + 1) =
      (List.range 4).foldl (fun s e ↦ qsBody F a c t idx s (4 * j + e)) (cur F a c t idx j) := by
    rw [cur, cur, show 4 * (j + 1) = 4 * j + 4 by ring, qsRun_chunk]
  have hwords : ∀ e < 4, ∀ m : Fin 8,
      Words 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).1 ∧
      Words 3 (laneTerms F a c t (64 * idx + 4 * j) ((roundSources idx).1 + 4 * j)
        ((roundSources idx).2 + 4 * j) e m).2 := fun e he m ↦
    ⟨fun q hq ↦ (pairV_toNat H m he hq).1 ▸ BitVec.isLt _,
      fun q hq ↦ (pairV_toNat H m he hq).2 ▸ BitVec.isLt _⟩
  refine ⟨I.idxLt, by omega, hrsp.trans I.rsp, I.al, fun i hi ↦ P.kept _ (I.fMap i hi), hf, ?_, ?_,
    fun kk hkk ↦ (hrow kk (by omega)).trans (I.spr kk hkk), (hrow 3 (by omega)).trans I.cr,
    fun i ↦ (hrow _ (by omega)).trans (I.t1r i), fun i ↦ (hrow _ (by omega)).trans (I.t2r i),
    hrows I.wa I.apW, hrows I.wc I.apC, fun i ↦ hrows (I.wt i) (I.apT i), I.apW, I.apC, I.apT,
    fun q hq ↦ wordAt_keepF hf (I.b2 q hq) hsame (by unfold b2Off frameLocals; omega)
      (by unfold b2Off; omega),
    fun kk hkk q hq ↦ wordAt_keepF hf (I.md kk hkk q hq) hsame
      (by interval_cases kk <;> simp only [mdOff, frameLocals] <;> omega)
      (by interval_cases kk <;> simp only [mdOff] <;> omega),
    I.wb, I.wm, fun m hm tt htt w ↦ ?_, fun m ↦ ?_, ?_⟩
  · rw [P.rax, I.rax, BitVec.ofNat_add_ofNat]
    congr 1
    ring
  · rw [P.r11, I.r11, ofNat_r11 hj]
  · simp only [hm, htt, and_self, ↓reduceIte]
    have := P.acc m hm tt htt w w.isLt
    rw [I.rsp] at this
    exact wordAt_of_byteOf this
  · have hl := accPoly_lanes H m (acc := acc m)
      (acc' := fun tt w ↦ if (m : ℕ) < 8 ∧ tt < 5 then accAfter (innerEnv d (rbOf d)) m tt w
        else acc m tt w)
      (hacc0 m) (fun tt htt w ↦ by simp only [m.isLt, htt, and_self, ↓reduceIte])
    rw [hl, I.accP m, hcur, (qsRun_four I.wcur hwords m).2]
  · rw [hcur]
    exact (qsRun_four (m := 0) I.wcur hwords).1

/-- **The loop over a run's positions**: from iteration `j < 16` at directive 289, the machine
reaches the outer latch (653) with all sixteen done. -/
theorem inner_loop (hp : Placed code k) {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlt : Lift tr Rd Wr) (hc : InnerConf Rd Wr A fb) {j : ℕ} {acc : ℕ → ℕ → Ymm} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 289)) (I : InnerInv A F a c t fb idx j acc st.data)
    (hj : j < 16) {R : MachineState → Prop}
    (cont : ∀ st' acc', st'.pc = Host.addrOf (k + 653) →
      InnerInv A F a c t fb idx 16 acc' st'.data →
      SameOutside st.data.dmem st'.data.dmem (innerScratch fb) →
      (∀ r, r ≠ .rax → r ≠ .r11 → r ≠ .rdx → r ≠ .r13 → r ≠ .r14 →
        reg st'.data r = reg st.data r) →
      st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem →
      Eventually tr R st') :
    Eventually tr R st := by
  refine inner_step hp hlt hpc (inner_ok I hj) (inner_in I hj hc) fun st' P ↦ ?_
  have I' := inv_step I hj P
  have hsame : SameOutside st.data.dmem st'.data.dmem (innerScratch fb) := by
    rw [← I.rsp]; exact P.same
  rcases P.pc with ⟨hpc', hne⟩ | ⟨hpc', heq⟩
  · rw [I.r11, ofNat_r11 hj] at hne
    have hj' : j + 1 < 16 := by
      by_contra h
      exact hne ((ofNat_small_eq_zero (by omega)).mpr (by omega))
    exact inner_loop hp hlt hc hpc' I' hj' fun st'' acc'' hpc'' I'' hs'' hr'' hdf'' hk'' ↦
      cont st'' acc'' hpc'' I'' (fun p hp' ↦ (hs'' p hp').trans (hsame p hp'))
        (fun r h1 h2 h3 h4 h5 ↦ (hr'' r h1 h2 h3 h4 h5).trans (P.regs r h1 h2 h3 h4 h5))
        (hdf''.trans P.df) (fun p hp' ↦ hk'' p (P.kept p hp'))
  · rw [I.r11, ofNat_r11 hj] at heq
    have hj' : j + 1 = 16 := by
      have := (ofNat_small_eq_zero (by omega)).mp heq
      omega
    rw [hj'] at I'
    exact cont st' _ hpc' I' hsame P.regs P.df P.kept
termination_by 16 - j

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
