module

public import ProverX64V3Clmul.Execute.KeccakInput.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Runtime.Ghost.Walks
public import ProverX64V3Clmul.KeccakGkr.Blocks
import Elf.X64.Sym.Lemmas
import ProverAsm.Heavy

/-!
# `isa::keccak::keccak_input` meets its contract (x86-64)

`keccakInput_E`: `KeccakInputE` on any run `E`, with 424 bytes of stack, from the pinned code alone; `keccakInput_spec`: the sequential contract. The function calls
nothing on the paths a call takes (its bounds check never fails, and the walk does not reach it).
-/

namespace ProverX64V3Clmul.Execute.KeccakInput

open NativeRustcX64 hiding bytesOf
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding byteOf
open ProverAsm.Runtime.X64.Fmt
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Keccak (InputIn KeccakInputE)
open ProverX64V3Clmul.Execute.KeccakKeccakInput
open ProverAsm.Model.Execute (keccakInputOf keccakFill)
open ProverAsm.Statement.TranscriptTier (NotOwned)
open LeanVM.Parameters LeanVM.Semantics

/-- Nothing else is written. -/
abbrev NoX : BitVec 64 → Prop := fun _ ↦ False

/-! ## Bytes of values -/

theorem byteOf_trunc (x : BitVec 64) {w : Width} {t : Nat} (h : 8 * (t + 1) ≤ w.bits) :
    byteOf (ext w (low w x)) t = byteOf x t := by
  have hw : w.bits ≤ 64 := by cases w <;> decide
  refine byteOf_ext fun j hj ↦ ?_
  unfold ext low
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (show j + 8 * t < 64 by omega),
    decide_eq_true (show j + 8 * t < w.bits by omega), Bool.true_and, Bool.true_and]

theorem byteOf_zext (x : BitVec 64) {w w' : Width} {t : Nat} (h' : 8 * (t + 1) ≤ w'.bits) (h : 8 * (t + 1) ≤ w.bits) :
    byteOf (UnOp.apply (.zext w') w x) t = byteOf x t := by
  have hw : w.bits ≤ 64 := by cases w <;> decide
  refine byteOf_ext fun j hj ↦ ?_
  show (((x.setWidth w'.bits).setWidth w.bits).setWidth 64).getLsbD (j + 8 * t) = _
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    decide_eq_true (show j + 8 * t < 64 by omega), decide_eq_true (show j + 8 * t < w.bits by omega),
    decide_eq_true (show j + 8 * t < w'.bits by omega), Bool.true_and, Bool.true_and, Bool.true_and]

theorem byteOf_bytesOf (x : BitVec 64) {s n t : Nat} (ht : t < n) (hn : n ≤ 8) :
    byteOf (bytesOf x s n) t = byteOf x (s + t) := by
  refine byteOf_ext fun j hj ↦ ?_
  unfold bytesOf
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true (show j + 8 * t < 64 by omega), decide_eq_true (show j + 8 * t < 8 * n by omega), Bool.true_and,
    Bool.true_and, show j + 8 * t + 8 * s = j + 8 * (s + t) by omega]
  rfl

theorem rdB_word {reads : List (K × K)} {i t : Nat} (ht : t < 8) :
    rdB reads (8 * i + t) = byteOf (rd reads i).toBitVec t := by
  unfold rdB
  rw [show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]

theorem toBitVec_zero {x : UInt64} : x.toBitVec = BitVec.ofNat 64 0 ↔ x = 0 :=
  UInt64.toBitVec_inj (b := 0)

theorem low8_zero (x : BitVec 64) : low .W8 x = low .W8 (BitVec.ofNat 64 0) ↔ byteOf x 0 = 0 := by
  show x.setWidth 8 = 0#8 ↔ _
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, ← UInt8.toNat_inj, byteOf, UInt8.toNat_ofNat', Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  exact Iff.rfl

section
variable [Kraken.Labels] {env : Env} {r : Nat} {odd : Bool}

/-- A byte of region `r` before the walk. -/
def was (env : Env) (r o : Nat) : UInt8 := (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0

theorem srcL_ok {v : Sym} {t o : Nat} (h : srcL r v t = some o) : byteOf (v.eval env) t = was env r o := by
  cases v
  case load r' o' n =>
    simp only [srcL] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, h1, h2⟩ := hc
      obtain rfl := Option.some.inj h
      exact byteOf_load h1 h2
    · cases h
  all_goals simp only [srcL, reduceCtorEq] at h

theorem srcI_ok (hodd : oddB.eval env = odd) {v : Sym} {t o : Nat} (h : srcI r odd v t = some o) :
    byteOf (v.eval env) t = was env r o := by
  cases v
  case ite c a b =>
    simp only [srcI] at h
    split at h
    · rename_i hc
      obtain rfl := beq_iff_eq.mp hc
      show byteOf (if oddB.eval env then a.eval env else b.eval env) t = _
      rw [hodd]
      cases odd
      · exact srcL_ok h
      · exact srcL_ok h
    · cases h
  all_goals
    refine srcL_ok ?_
    exact h

theorem srcU_ok {f : Sym → Nat → Option Nat}
    (hf : ∀ {v : Sym} {t o : Nat}, f v t = some o → byteOf (v.eval env) t = was env r o) {v : Sym} {t o : Nat}
    (h : srcU f v t = some o) : byteOf (v.eval env) t = was env r o := by
  cases v
  case un op w a =>
    cases op
    case bytes s n =>
      simp only [srcU] at h
      split at h
      · rename_i hc
        exact (byteOf_bytesOf _ hc.1 hc.2).trans (hf h)
      · cases h
    case trunc =>
      simp only [srcU] at h
      split at h
      · rename_i hc
        exact (byteOf_trunc _ hc).trans (hf h)
      · cases h
    case zext w' =>
      simp only [srcU] at h
      split at h
      · rename_i hc
        exact (byteOf_zext _ hc.1 hc.2).trans (hf h)
      · cases h
    all_goals
      refine hf ?_
      exact h
  all_goals
    refine hf ?_
    exact h

/-- **A value's byte is the byte that `src` names.** -/
theorem src_ok (hodd : oddB.eval env = odd) {v : Sym} {t o : Nat} (h : src r odd v t = some o) :
    byteOf (v.eval env) t = was env r o := srcU_ok (srcU_ok (srcI_ok hodd)) h

/-- **A byte a leaf writes.** -/
theorem bOk_ok {Sy : SState} {d : MachineData} (hm : Match env Sy d) {s j o : Nat} (hodd : oddB.eval env = odd)
    {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) (hj : j < n) (h : bOk s odd Sy.mem r j o = true) :
    d.dmem.get? (b + BitVec.ofNat 64 j) = some (was env s o) := by
  rw [hm.mem r b n hb j hj]
  unfold memByte
  unfold bOk at h
  split at h
  · rename_i v t hf
    rw [hf]
    exact congrArg some (src_ok hodd (beq_iff_eq.mp h))
  · cases h

theorem bOk2_ok {Sy : SState} {d : MachineData} (hm : Match env Sy d) {s j o : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (hj : j < n) (h : bOk2 s Sy.mem r j o = true) :
    d.dmem.get? (b + BitVec.ofNat 64 j) = some (was env s o) := by
  unfold bOk2 at h
  rw [Bool.and_eq_true] at h
  cases ho : oddB.eval env
  · exact bOk_ok hm ho hb hj h.1
  · exact bOk_ok hm ho hb hj h.2

/-! ## The flags -/

theorem oddB_eval {b : Bool} (h : ((env.vars 4).setWidth 8).toNat = b.toNat) : oddB.eval env = b := by
  have h' : low .W8 (env.vars 4) = if b then 1#8 else 0#8 := by
    apply BitVec.eq_of_toNat_eq
    refine Eq.trans h ?_
    cases b <;> rfl
  show (!(low .W8 (ext .W8 (low .W8 (env.vars 4) &&& low .W8 (BitVec.ofNat 64 1))) ==
    low .W8 (BitVec.ofNat 64 0))) = b
  rw [h']
  cases b <;> decide

theorem valB_eval {b : Bool} (h : ((env.vars 4 >>> 16).setWidth 8).toNat = b.toNat) : valB.eval env = b := by
  have hbit : (env.vars 4).getLsbD 16 = b := by
    have e := congrArg (fun n : Nat ↦ n.testBit 0) h
    have e1 : ((env.vars 4 >>> 16).setWidth 8).getLsbD 0 = b.toNat.testBit 0 := e
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at e1
    refine Eq.trans ?_ (e1.trans (by cases b <;> decide))
    rfl
  have h' : low .W32 (bytesOf (env.vars 4) 0 4) &&& low .W32 (BitVec.ofNat 64 65536) =
      if b then 65536#32 else 0#32 := by
    show (bytesOf (env.vars 4) 0 4).setWidth 32 &&& 65536#32 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm : ∀ i < 32, (65536#32).getLsbD i = decide (i = 16) := by decide
    rw [BitVec.getLsbD_and, hm i hi]
    by_cases h16 : i = 16
    · subst h16
      rw [BitVec.getLsbD_setWidth]
      unfold bytesOf
      rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      have hbit' : (env.vars 4).toNat.testBit 16 = b := hbit
      rw [show 16 + 8 * 0 = 16 from rfl, hbit']
      cases b <;> decide
    · rw [decide_eq_false h16, Bool.and_false]
      cases b
      · exact BitVec.getLsbD_zero.symm
      · exact ((hm i hi).trans (decide_eq_false h16)).symm
  show (!(low .W32 (ext .W32 (low .W32 (bytesOf (env.vars 4) 0 4) &&& low .W32 (BitVec.ofNat 64 65536))) ==
    low .W32 (BitVec.ofNat 64 0))) = b
  rw [h']
  cases b <;> decide

/-! ## The conditions -/

/-- The walk's environment reads `reads` in region 2. -/
def ReadsOk (env : Env) (reads : List (K × K)) : Prop := ∀ o < 272, was env 2 o = rdB reads o

variable {reads : List (K × K)}

theorem wi_ok (hr : ReadsOk env reads) {v : Sym} {i : Nat} (h : wi v = some i) :
    v.eval env = (rd reads i).toBitVec := by
  cases v
  case load r' o n =>
    simp only [wi] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      obtain rfl := Option.some.inj h
      refine congrArg UInt64.toBitVec (eq_of_bytes (x := UInt64.ofBitVec (env.load 2 o 8)) fun t ht ↦ ?_)
      show byteOf (env.load 2 o 8) t = _
      rw [byteOf_load ht (Nat.le_refl 8), ← rdB_word ht, show 8 * (o / 8) + t = o + t by omega]
      exact hr (o + t) (by omega)
    · cases h
  all_goals simp only [wi, reduceCtorEq] at h

theorem word_ok (hr : ReadsOk env reads) {v : Sym} {z : ZK} (h : (wi v).map ZK.word = some z) :
    v.eval env = BitVec.ofNat 64 0 ↔ z.Holds reads := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [wi_ok hr hi]
  exact toBitVec_zero

theorem zcW_ok (hr : ReadsOk env reads) {v : Sym} {z : ZK} (h : zcW v = some z) :
    v.eval env = BitVec.ofNat 64 0 ↔ z.Holds reads := by
  cases v
  case bin op w a b =>
    simp only [zcW] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      show ext .W64 ((low .W64 (a.eval env)).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 32))) = _ ↔ _
      rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide, low_W64, wi_ok hr hi]
      exact (Iff.of_eq (congrArg (· = BitVec.ofNat 64 0) (ext_W64 _))).trans toBitVec_zero
    · split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        show ext .W64 (low .W64 (a.eval env) ||| low .W64 (b.eval env)) = _ ↔ _
        rw [low_W64, low_W64, wi_ok hr hi, wi_ok hr hj]
        refine (Iff.of_eq (congrArg (· = BitVec.ofNat 64 0) (ext_W64 _))).trans (BitVec.or_eq_zero_iff.trans ?_)
        exact and_congr toBitVec_zero toBitVec_zero
      · cases h
  all_goals
    refine word_ok hr ?_
    exact h

theorem zcS_ok (hr : ReadsOk env reads) (hodd : oddB.eval env = odd) {b : SBool} {z : ZK} (h : zcS odd b = some z) :
    b.eval env = true ↔ z.Holds reads := by
  cases b
  case cmp op w v x =>
    simp only [zcS] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · rename_i hw
        subst hw
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · rename_i hlt
          obtain rfl := Option.some.inj h
          show (low .W8 (v.eval env) == low .W8 (BitVec.ofNat 64 0)) = true ↔ rdB reads o = 0
          rw [beq_iff_eq, low8_zero, src_ok hodd ho, hr o hlt]
        · cases h
      · split at h
        · rename_i hw
          subst hw
          show (low .W64 (v.eval env) == low .W64 (BitVec.ofNat 64 0)) = true ↔ _
          rw [beq_iff_eq, low_W64, low_W64]
          exact zcW_ok hr h
        · cases h
    · cases h
  all_goals simp only [zcS, reduceCtorEq] at h

/-- **What a branch taken says.** -/
theorem zc_ok (hr : ReadsOk env reads) (hodd : oddB.eval env = odd) {c : SBool × Bool} (hc : c.1.eval env = c.2)
    {z : ZK} {p : Bool} (h : zc odd c = some (z, p)) : z.Holds reads ↔ p = true := by
  obtain ⟨b, q⟩ := c
  dsimp only at hc
  have key : ∀ b' : SBool, b' = b → (zcS odd b').map (fun z ↦ (z, q)) = some (z, p) → (z.Holds reads ↔ p = true) := by
    rintro b' rfl h
    obtain ⟨z', hz, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [← zcS_ok hr hodd hz, hc]
  cases b
  case not b =>
    obtain ⟨z', hz, e⟩ := Option.map_eq_some_iff.mp (show (zcS odd b).map (fun z ↦ (z, !q)) = some (z, p) from h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [← zcS_ok hr hodd hz, ← (show (!b.eval env) = q from hc), Bool.not_not]
  all_goals exact key _ rfl h

theorem fails_ok (hr : ReadsOk env reads) (hodd : oddB.eval env = odd) {cs : List (SBool × Bool)}
    (hc : CondsOk env cs) {Z : List ZK} (h : fails odd cs Z = true) : ¬∀ z ∈ Z, z.Holds reads := by
  obtain ⟨c, hcs, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i z hz
    intro ha
    have := (zc_ok hr hodd (mem_of_allOf hc hcs) hz).mp (ha z (List.contains_iff_mem.mp h))
    cases this
  · cases h

theorem allZ_ok (hr : ReadsOk env reads) (hodd : oddB.eval env = odd) {cs : List (SBool × Bool)}
    (hc : CondsOk env cs) {Z : List ZK} (h : allZ odd cs Z = true) : ∀ z ∈ Z, z.Holds reads := by
  intro z hz
  obtain ⟨c, hcs, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h z hz)
  exact (zc_ok hr hodd (mem_of_allOf hc hcs) (beq_iff_eq.mp h)).mpr rfl

theorem val_of {b : Bool} (hv : valB.eval env = b) {cs : List (SBool × Bool)} (hc : CondsOk env cs) {p : Bool}
    (h : cs.contains (valB, p) = true) : b = p :=
  hv.symm.trans (mem_of_allOf hc (List.contains_iff_mem.mp h))

end

/-! ## The model's claims -/

section
variable {reads : List (K × K)}

theorem stB_eq {b : Nat} (hb : b < 136) : stB reads b = rdB reads b := by
  unfold stB rdB stL lnIx
  rw [show (false || decide (17 ≤ b / 8)) = false by rw [Bool.false_or]; exact decide_eq_false (by omega)]
  rfl

theorem valZ_iff : (∀ z ∈ valZ, z.Holds reads) ↔ valOk reads := by
  rw [valOk_iff]
  constructor
  · intro h
    refine ⟨fun b h1 h2 ↦ ?_, h (.hi 28) (by decide), h (.word 29) (by decide), h (.hi 32) (by decide),
      h (.word 33) (by decide)⟩
    have := h (.byte (42 + (b - 42)))
      (List.mem_append_left _ (List.mem_map.mpr ⟨b - 42, List.mem_range.mpr (by omega), rfl⟩))
    rw [show 42 + (b - 42) = b by omega] at this
    exact (stB_eq (by omega)).trans this
  · rintro ⟨h1, h2, h3, h4, h5⟩ z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      have hb := List.mem_range.mp hb
      exact (stB_eq (by omega)).symm.trans (h1 _ (by omega) (by omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact h2
      · exact h3
      · exact h4
      · exact h5

theorem flatZ_iff : (∀ z ∈ flatZ, z.Holds reads) ↔ ∀ i, 26 ≤ i → i < 34 → rd reads i = 0 := by
  constructor
  · intro h i h1 h2
    have a := h (.two 26 27) (by decide)
    have b := h (.two 28 29) (by decide)
    have c := h (.two 30 31) (by decide)
    have d := h (.two 32 33) (by decide)
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by omega
    · exact a.1
    · exact a.2
    · exact b.1
    · exact b.2
    · exact c.1
    · exact c.2
    · exact d.1
    · exact d.2
  · intro h z hz
    simp only [flatZ, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨h _ (by decide) (by decide), h _ (by decide) (by decide)⟩

theorem rdB_spO {b : Nat} : rdB reads (spO b) = spliceB reads b := by
  unfold rdB spO spliceB
  split
  · rw [show (8 * 26 + (b - 42)) / 8 = 26 + (b - 42) / 8 by omega, show (8 * 26 + (b - 42)) % 8 = (b - 42) % 8 by omega]
  · split
    · rw [show (8 * 30 + (b - 62)) / 8 = 30 + (b - 62) / 8 by omega,
        show (8 * 30 + (b - 62)) % 8 = (b - 62) % 8 by omega]
    · rw [show (8 * lnIx false (b / 8) + b % 8) / 8 = lnIx false (b / 8) by omega,
        show (8 * lnIx false (b / 8) + b % 8) % 8 = b % 8 by omega]
      rfl

theorem spO_lt {b : Nat} (hb : b < 200) : spO b < 272 := by
  have : lnIx false (b / 8) ≤ b / 8 + 1 := by unfold lnIx; split <;> omega
  unfold spO
  split
  · omega
  · split <;> omega

end

/-! ## The steps -/

section
variable [Host] {k S : Nat} {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {A : Cut2} {Sy : SState}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **A cut's three regions are the run's**: the frame, the result, the reads, which the code only reads. -/
theorem cut_in {E : RunCfg} (hE : E.Walks) (hst : StackOk m0 S) (hF : fsz ≤ S) (hI : InputIn E S m0) {Q : BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Q NoH A P g st rel)
    (hrs : A.rs = [(17, 432), (Reg64.rdi.idx, 216), (Reg64.rdx.idx, 272)]) (hro : A.ro = [2]) (d : DataMem) : A.In (E.Rd d) (E.Wr d) g := by
  intro j b n hb i hi
  change (A.rs.map fun q ↦ (g q.1, q.2))[j]? = some (b, n) at hb
  rw [hrs, List.map_cons, List.map_cons, List.map_cons, List.map_nil, show g 17 = rspOf m0 - BitVec.ofNat 64 fsz from hA.fixed.base_eq,
    show g Reg64.rdi.idx = reg m0 .rdi from hA.fixed.regs .rdi, show g Reg64.rdx.idx = reg m0 .rdx from hA.fixed.regs .rdx] at hb
  match j with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    have h0 := hst.1
    have h1 := hst.2.1
    have hf : fsz = 424 := rfl
    have hbN : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := KeccakGkr.toNat_sub_of_le (by omega)
    have hiN : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf m0 - BitVec.ofNat 64 fsz).toNat + i :=
      KeccakGkr.toNat_add_of_lt (by rw [hbN]; omega)
    have := hE.stk d _ (hI.stk _ ((KeccakGkr.scratchRet_iff h0 h1).2 (by rw [hiN, hbN]; omega)))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    have := hI.out d _ (ProverAsm.Runtime.inRange_at _ hi)
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 2 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb
    exact ⟨hI.reads d _ (ProverAsm.Runtime.inRange_at _ hi), fun h ↦ (h (by rw [hro]; exact List.mem_singleton_self _)).elim⟩
  | j + 3 => simp at hb

/-- **A walk whose leaves pass a check.** -/
theorem walk_chk {E : RunCfg} (hE : E.Walks) {Q : BitVec 64 → Prop} {lv : Option (List Leaf)} {cuts : List Nat} (hp : Placed code k)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Q NoH A P g st rel)
    (hin : A.In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g) (hw : run code (jumpTable code) cuts A.i A.S = lv)
    {p : Leaf → Bool} (hc : chk p lv = true) (hret : ∀ lf, p lf = true → lf.stop.RetOk (A.envAt k g st.data) k)
    {R : MachineState → Prop} (cont : ∀ lf, p lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually E.tr R st') : Eventually E.tr R st := by
  cases lv with
  | none => cases hc
  | some lv =>
    have hc : lv.all p = true := hc
    have key : ∀ {T : Leaf → Prop}, (∀ lf, p lf = true → T lf) → ∀ {l : List Leaf}, l.all p = true → AllOf T l := by
      intro T hT l
      induction l with
      | nil => exact fun _ ↦ trivial
      | cons a l ih =>
        intro h
        rw [List.all_cons, Bool.and_eq_true] at h
        exact ⟨hT a h.1, ih h.2⟩
    exact hE.walk hp hw hA.wf (key hret hc) (hin.rd _ _) (hin.wr _ _) hA.pc hA.m (key cont hc)

/-- An object of the contract is the function's. -/
theorem own_of (hs : StackOk m0 S) (hF : fsz ≤ S) {a : BitVec 64} {n : Nat} (hn : 0 < n) (h : OutOk σ0 m0 S a n) :
    Own σ0 S fsz NoX m0 (a, n) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  refine ⟨hn, h2, fun i hi ↦ ?_⟩
  have hsc : ¬scratchRet m0 S (a + BitVec.ofNat 64 i) :=
    ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' h2 (ProverX64V3Clmul.Calib.frame_noWrap hs) h5 (inRange_add hi)
  refine ⟨?_, hsc⟩
  rintro (h | h | h | h)
  · exact h3 _ ⟨_, List.mem_singleton_self _, inRange_add hi⟩ h
  · rw [below_iff hs hF] at h
    dsimp only at h
    exact hsc ((scratchRet_iff hs).mpr ⟨h.1, by omega⟩)
  · exact h
  · have := h1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- What the function keeps. -/
def Kp (rt : Runtime) (σ0 : RtState) (m0 d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 NoX σ0 d.dmem ∧ HoleKept m0 d

/-- What a leaf keeps. -/
theorem kp_leaf (hrt : RtPre rt S σ0 m0) (hF : fsz ≤ S) (hgot : GotApart (reg m0 .rdi) 216)
    (hA : At2 k m0 fsz (Out σ0 S fsz NoX m0) NoH A P g st (rtRel (Rl σ0 NoX))) (hk : Kp rt σ0 m0 st.data)
    (h0 : A.rs[0]? = some (17, 432)) (h1 : A.rs[1]? = some (5, 216)) (hb : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : List (Nat × Nat × Nat)} (hw : writesWithin Sy l = true)
    (hl : limOk [1] A l = true) : Kp rt σ0 m0 st1.data := by
  have hg : ∀ r ∈ [1], ∀ q n, (A.regions g)[r]? = some (q, n) → GotApart q n := by
    intro r hr q n hq
    rw [List.mem_singleton] at hr
    subst hr
    have h := (reg1 hA h1).symm.trans hq
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hgot
  exact ⟨hm.df.trans hk.1, rtIn_leaf hrt hF (fun _ h ↦ h) hA h0 hb hg hm hw hl hk.2.1,
    hk.2.2.trans (HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun p h ↦ kept_out (fun _ h ↦ h) hA.kept
      (lim_ok hrt hF hA h0 hb hg hl h).1)⟩

/-- **A return.** -/
theorem ret_done (hrt : RtPre rt S σ0 m0) (hF : fsz ≤ S) (hgot : GotApart (reg m0 .rdi) 216)
    (hA : At2 k m0 fsz (Out σ0 S fsz NoX m0) NoH A P g st (rtRel (Rl σ0 NoX))) (hk : Kp rt σ0 m0 st.data)
    (h0 : A.rs[0]? = some (17, 432)) (h1 : A.rs[1]? = some (5, 216)) (hb : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hex : exitOk fsz A.toCut Sy (.var 16) lims = true) (hl : limOk [1] A lims = true)
    (hd : (A.dirty ++ lims).all
      (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ fsz)) || (q.1 == 1 && decide (q.2.2 ≤ 216))) = true) :
    st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧ st1.data.df = false ∧
      RtPost rt S σ0 σ0 (InRange (reg m0 .rdi) inputBytes) m0 st1.data ∧ HoleKept m0 st1.data := by
  have hw : writesWithin Sy lims = true := by
    simp only [exitOk, Bool.and_eq_true] at hex
    exact hex.2
  obtain ⟨hdf, hrt1, hh⟩ := kp_leaf hrt hF hgot hA hk h0 h1 hb hm hw hl
  obtain ⟨e1, e2, e3, e4⟩ := exitR hrt hF hA h0 h1 hm hpc hex hd
  refine ⟨e1, e2, hdf, ⟨e3, hrt1.1.1.1, hrt1.1.1.2.1, e4.mono fun p h ↦ ?_, fun p hp ↦ ?_, hrt1.1.1.2.2, hrt1.1.2⟩, hh⟩
  · exact h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left fun h ↦ h.elim id False.elim
  · exact (hrt1.2 p hp).imp_right fun h ↦ h.elim .inl fun h ↦ h.elim

theorem entry_at (hrt : RtPre rt S σ0 m0) (hF : fsz ≤ S) (hout : OutOk σ0 m0 S (reg m0 .rdi) 216)
    (hrd : OutOk σ0 m0 S (reg m0 .rdx) 272) (hap : Apart (reg m0 .rdx) 272 (reg m0 .rdi) 216) :
    At2 k m0 fsz (Out σ0 S fsz NoX m0) NoH entry (fun _ d ↦ d = m0) (entryG m0 fsz []) ⟨m0, Host.addrOf k⟩
      (rtRel (Rl σ0 NoX)) := by
  refine entry1 (rest := [(Reg64.rdi.idx, 216), (Reg64.rdx.idx, 272)]) (labs := []) (lw := []) (ret := 0) (ro := [2])
    (rs0 := [(reg m0 .rdi, 216), (reg m0 .rdx, 272)]) hrt hF (fun _ h ↦ h.elim) (entry_regs (by decide)) ?_ ?_
    (fun _ h ↦ by cases h) rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact own_of hrt.1 hF (Nat.succ_pos 215) hout
    · exact own_of hrt.1 hF (Nat.succ_pos 271) hrd
  · intro r r' x x' hro hne h h'
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    have hlt' := (List.getElem?_eq_some_iff.mp h').1
    simp only [List.length_cons, List.length_nil] at hlt hlt'
    obtain rfl : r = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
      omega
    obtain rfl : r' = 1 := by omega
    obtain rfl : (reg m0 .rdi, 216) = x := Option.some.inj h
    obtain rfl : (reg m0 .rdx, 272) = x' := Option.some.inj h'
    exact Or.symm hap

omit [Host] in
/-- The reads' bytes in memory. -/
theorem reads_bytes {d : DataMem} {a : BitVec 64} {reads : List (K × K)} (hl : reads.length = 17)
    (h : LimbsAt d a reads) {o : Nat} (ho : o < 272) : d.get? (a + BitVec.ofNat 64 o) = some (rdB reads o) := by
  have hc : o / 16 < reads.length := by omega
  obtain ⟨h1, h2⟩ := h (o / 16) hc
  have hg : reads.getD (o / 16) (0, 0) = reads[o / 16] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    rfl
  unfold rdB rd
  rw [show o / 8 / 2 = o / 16 by omega, hg]
  split
  · have := word_byte (x := reads[o / 16].1.lane.toBitVec) h1 (i := o % 8) (by omega)
    rwa [addr_add, show 16 * (o / 16) + o % 8 = o by omega] at this
  · have := word_byte (x := reads[o / 16].2.lane.toBitVec) h2 (i := o % 8) (by omega)
    rwa [addr_add, show 16 * (o / 16) + 8 + o % 8 = o by omega] at this

/-- The frame's byte `o`. -/
abbrev fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- At the copy: the frame holds the input and the fill. -/
def CopyP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (reads : List (K × K)) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Kp rt σ0 m0 d ∧ (∀ b < 200, d.dmem.get? (fr m0 (176 + b)) = some (spliceB reads b)) ∧
    ∀ t < 8, d.dmem.get? (fr m0 (32 + t)) = some (byteOf (rd reads 17).toBitVec t)

/-- The result at `a`. -/
def ResAt (fl : KeccakFlags) (reads : List (K × K)) (a : BitVec 64) (d : DataMem) : Prop :=
  match keccakInputOf fl reads with
  | some lanes => WordAt d a 8 0 ∧
      (∀ l (hl : l < 25), WordAt d (a + BitVec.ofNat 64 (8 + 8 * l)) 8 (lanes[l]'hl).toNat) ∧
      WordAt d (a + 208#64) 8 (keccakFill fl reads).lane.toNat
  | none => WordAt d a 8 1 ∧ ∃ c < 17, WordAt d (a + 8#64) 8 c

/-- What the function returns. -/
def Ret (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (fl : KeccakFlags) (reads : List (K × K))
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ st.data.df = false ∧
    RtPost rt S σ0 σ0 (InRange (reg m0 .rdi) inputBytes) m0 st.data ∧ HoleKept m0 st.data ∧
    ResAt fl reads (reg m0 .rdi) st.data.dmem

/-- A literal word a leaf writes in the result. -/
theorem litOk_ok {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {b : BitVec 64} {n j c : Nat}
    (hb : env.regions[1]? = some (b, n)) (hj : j + 8 ≤ n) (hc : c < 2 ^ 64) (h : litOk Sy.mem j c = true) :
    WordAt d.dmem (b + BitVec.ofNat 64 j) 8 c := by
  have := ProverAsm.Runtime.X64.Reserve.wordAt_at hm (v := .lit c) hb hj fun t ht ↦
    beq_iff_eq.mp (List.all_eq_true.mp h t (List.mem_range.mpr ht))
  rwa [show (Sym.lit c).eval env = BitVec.ofNat 64 c from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this

omit [Host] in
/-- A word of 8 known bytes. -/
theorem word_of {d : DataMem} {a : BitVec 64} {x : UInt64} {j : Nat}
    (h : ∀ t < 8, d.get? (a + BitVec.ofNat 64 (j + t)) = some (byteOf x.toBitVec t)) :
    WordAt d (a + BitVec.ofNat 64 j) 8 x.toNat :=
  ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes (x := x.toBitVec) fun t ht ↦ by rw [addr_add]; exact h t ht

omit [Host] in
/-- Two checks. -/
theorem and_of {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rwa [Bool.and_eq_true] at h

/-- With `val`, a failing claim of `valZ` leaves no input. -/
theorem none_val {env : Env} {lf : Leaf} {fl : KeccakFlags} {reads : List (K × K)}
    (hr : ReadsOk env reads) (hodd : oddB.eval env = fl.odd) (hval : valB.eval env = fl.val)
    (hc : CondsOk env lf.conds)
    (hb : lf.conds.contains (valB, true) = true) (hf : fails false lf.conds valZ = true) :
    keccakInputOf fl reads = none := by
  have hv : fl.val = true := val_of hval hc hb
  have ho : oddB.eval env = false := hodd.trans (odd_of_val hv)
  have hn := fails_ok hr ho hc hf
  rw [valZ_iff] at hn
  exact input_val_none hv hn

/-- Without `val`, a failing claim of `flatZ` leaves no input. -/
theorem none_flat {env : Env} {lf : Leaf} {fl : KeccakFlags} {reads : List (K × K)}
    (hr : ReadsOk env reads) (hodd : oddB.eval env = fl.odd) (hval : valB.eval env = fl.val)
    (hc : CondsOk env lf.conds)
    (hb : lf.conds.contains (valB, false) = true) (hf : fails false lf.conds flatZ = true)
    (ht : fails true lf.conds flatZ = true) : keccakInputOf fl reads = none := by
  have hv : fl.val = false := val_of hval hc hb
  have hn : ¬∀ z ∈ flatZ, z.Holds reads := by
    cases ho : fl.odd
    · exact fails_ok hr (hodd.trans ho) hc hf
    · exact fails_ok hr (hodd.trans ho) hc ht
  rw [flatZ_iff] at hn
  simp only [Classical.not_forall] at hn
  obtain ⟨i, h1, h2, h3⟩ := hn
  exact input_flat_none hv h1 h2 h3

/-- A leaf that returns the error. -/
theorem err_res {env : Env} {lf : Leaf} {d : MachineData} {fl : KeccakFlags} {reads : List (K × K)} {b : BitVec 64}
    (hr : ReadsOk env reads) (hodd : oddB.eval env = fl.odd) (hval : valB.eval env = fl.val)
    (hc : CondsOk env lf.conds)
    (hm : Match env lf.S d) (hr1 : env.regions[1]? = some (b, 216)) (h : errOk lf = true) :
    ResAt fl reads b d.dmem := by
  rw [errOk] at h
  obtain ⟨h, hx⟩ := and_of h
  obtain ⟨h, hcell⟩ := and_of h
  obtain ⟨htag, hc17⟩ := and_of h
  have hc17 := of_decide_eq_true hc17
  have hnone : keccakInputOf fl reads = none := by
    rw [Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · obtain ⟨hb, hf⟩ := and_of hx
      exact none_val hr hodd hval hc hb hf
    · obtain ⟨hx, ht⟩ := and_of hx
      obtain ⟨hb, hf⟩ := and_of hx
      exact none_flat hr hodd hval hc hb hf ht
  unfold ResAt
  rw [hnone]
  refine ⟨?_, _, hc17, litOk_ok hm hr1 (by decide) (Nat.lt_trans hc17 (by decide)) hcell⟩
  have := litOk_ok hm hr1 (by decide) (by decide) htag
  rwa [BitVec.add_zero] at this

/-- A leaf that returns the input without values. -/
theorem flat_res {env : Env} {lf : Leaf} {d : MachineData} {fl : KeccakFlags} {reads : List (K × K)} {b : BitVec 64}
    (hr : ReadsOk env reads) (hodd : oddB.eval env = fl.odd) (hval : valB.eval env = fl.val)
    (hc : CondsOk env lf.conds)
    (hm : Match env lf.S d) (hr1 : env.regions[1]? = some (b, 216)) (h : flatOk lf = true) :
    ResAt fl reads b d.dmem := by
  rw [flatOk] at h
  obtain ⟨h, ht⟩ := and_of h
  obtain ⟨h, hf⟩ := and_of h
  obtain ⟨hb, htag⟩ := and_of h
  have hv : fl.val = false := val_of hval hc hb
  have hat : flatAt fl.odd lf = true := by
    cases fl.odd
    · exact hf
    · exact ht
  rw [flatAt] at hat
  obtain ⟨h, hfi⟩ := and_of hat
  obtain ⟨hz, hby⟩ := and_of h
  obtain ⟨lanes, hkl, hlane⟩ := input_flat hv (flatZ_iff.mp (allZ_ok hr hodd hc hz))
  unfold ResAt
  rw [hkl]
  refine ⟨?_, fun l hl ↦ word_of fun t ht ↦ ?_, ?_⟩
  · have := litOk_ok hm hr1 (by decide) (by decide) htag
    rwa [BitVec.add_zero] at this
  · have hix : lnIx fl.odd l ≤ l + 1 := by unfold lnIx; split <;> omega
    rw [bOk_ok hm hodd hr1 (by omega) (List.all_eq_true.mp (List.all_eq_true.mp hby l (List.mem_range.mpr hl)) t
      (List.mem_range.mpr ht)), hr _ (by omega), rdB_word ht, hlane l hl]
    rfl
  · refine word_of (j := 208) fun t ht ↦ ?_
    have hix : (if fl.odd then 0 else 17) ≤ 17 := by split <;> omega
    rw [bOk_ok hm hodd hr1 (by omega) (List.all_eq_true.mp hfi t (List.mem_range.mpr ht)), hr _ (by omega),
      rdB_word ht, fill_eq]

/-- The leaf at the cut holds the input in the frame, and the model's checks pass. -/
theorem leaf_cut {env : Env} {lf : Leaf} {d : MachineData} {fl : KeccakFlags} {reads : List (K × K)} {b : BitVec 64}
    (hr : ReadsOk env reads) (hodd : oddB.eval env = fl.odd) (hval : valB.eval env = fl.val)
    (hc : CondsOk env lf.conds) (hm : Match env lf.S d) (hr0 : env.regions[0]? = some (b, 432))
    (h : cutOk lf = true) : fl.val = true ∧ valOk reads ∧
      edgeOk2 [] entry copyC copyC.rs.length lf.S [(0, 0, fsz)] = true ∧ writesWithin lf.S [(0, 0, fsz)] = true ∧
      (∀ j < 200, d.dmem.get? (b + BitVec.ofNat 64 (176 + j)) = some (spliceB reads j)) ∧
      ∀ t < 8, d.dmem.get? (b + BitVec.ofNat 64 (32 + t)) = some (byteOf (rd reads 17).toBitVec t) := by
  rw [cutOk] at h
  obtain ⟨h, hfi⟩ := and_of h
  obtain ⟨h, hby⟩ := and_of h
  obtain ⟨h, hz⟩ := and_of h
  obtain ⟨h, hb⟩ := and_of h
  obtain ⟨hed, hw⟩ := and_of h
  have hv := val_of hval hc hb
  have ho := hodd.trans (odd_of_val hv)
  refine ⟨hv, valZ_iff.mp (allZ_ok hr ho hc hz), hed, hw, fun j hj ↦ ?_, fun t ht ↦ ?_⟩
  · rw [bOk_ok hm ho hr0 (by omega) (List.all_eq_true.mp hby j (List.mem_range.mpr hj)), hr _ (spO_lt hj), rdB_spO]
  · rw [bOk_ok hm ho hr0 (by omega) (List.all_eq_true.mp hfi t (List.mem_range.mpr ht)), hr _ (by omega), rdB_word ht]

omit [Host] in
/-- The two kinds of leaves. -/
theorem leafOk_cases {lf : Leaf} (h : leafOk lf = true) :
    (lf.stop = .ret (.var 16) ∧ exitOk fsz entry.toCut lf.S (.var 16) lims = true ∧
      (errOk lf = true ∨ flatOk lf = true)) ∨ (lf.stop = .at 176 ∧ cutOk lf = true) := by
  unfold leafOk at h
  split at h
  · rename_i a hs
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hex⟩, h⟩ := h
    exact .inl ⟨hs, hex, h⟩
  · rename_i i hs
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .inr ⟨hs, h⟩
  · cases h

/-- **The copy to the result.** -/
theorem copy_step {E : RunCfg} (hE : E.Walks) (hp : Placed code k) (hrt : RtPre E.rt S σ0 m0) (hF : fsz ≤ S) (hI : InputIn E S m0)
    (hgot : GotApart (reg m0 .rdi) 216) {fl : KeccakFlags} {reads : List (K × K)} (hv : fl.val = true)
    (hok : valOk reads) (hA : At2 k m0 fsz (Out σ0 S fsz NoX m0) NoH copyC (CopyP E.rt σ0 m0 reads) g st (rtRel (Rl σ0 NoX))) :
    Eventually E.tr (Ret E.rt S σ0 m0 fl reads) st := by
  refine walk_chk hE hp hA (cut_in hE hrt.1 hF hI hA rfl rfl _) (cuts := []) rfl copy_chk (fun lf h ↦ ?_) fun lf h st1 ⟨hm, _, hpc⟩ ↦ ?_
  · unfold copyOk at h
    split at h
    · rename_i hs
      rw [hs]
      trivial
    · cases h
  unfold copyOk at h
  split at h
  · rename_i a hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ha, hex⟩, htag⟩, hby⟩, hfi⟩ := h
    rw [hs, beq_iff_eq.mp ha] at hpc
    obtain ⟨hk, hst, hfill⟩ := hA.p
    obtain ⟨e1, e2, e3, e4, e5⟩ := ret_done hrt hF hgot hA hk rfl rfl rfl hm hpc hex (by decide) (by decide)
    have hr1 := reg1 hA (n := 216) rfl
    have hwas : ∀ {o : Nat} {b : UInt8}, st.data.dmem.get? (fr m0 o) = some b →
        was (copyC.envAt k g st.data) 0 o = b := fun {o b} h ↦ by
      show (st.data.dmem.get? ((copyC.envAt k g st.data).base 0 + BitVec.ofNat 64 o)).getD 0 = b
      rw [Env.base_eq (reg0 hA (F := fsz) rfl), h]
      rfl
    refine .done _ ⟨e1, e2, e3, e4, e5, ?_⟩
    have hfe : (keccakFill fl reads).lane = rd reads 17 :=
      (fill_eq fl reads).trans (by simp only [odd_of_val hv, Bool.false_eq_true, ↓reduceIte])
    obtain ⟨lanes, hkl, hlane⟩ := input_val hv hok
    unfold ResAt
    rw [hkl]
    refine ⟨?_, fun l hl ↦ word_of fun t ht ↦ ?_, ?_⟩
    · have := litOk_ok hm hr1 (by decide) (by decide) htag
      rwa [BitVec.add_zero] at this
    · have hb := bOk2_ok hm hr1 (by omega)
        (List.all_eq_true.mp hby (8 * l + t) (List.mem_range.mpr (by omega)))
      rw [show 8 + 8 * l + t = 8 + (8 * l + t) by omega, hb, hwas (hst _ (by omega)), hlane l hl t ht]
    · refine word_of (j := 208) fun t ht ↦ ?_
      rw [bOk2_ok hm hr1 (by omega) (List.all_eq_true.mp hfi t (List.mem_range.mpr ht)), hwas (hfill t ht), hfe]
  · cases h

omit [Host] in
theorem cov : (entry.dirty ++ [(0, 0, fsz)]).all (covered [] [] entry copyC) = true := by decide +kernel

/-- **The entry.** -/
theorem entry_step {E : RunCfg} (hE : E.Walks) (hp : Placed code k) (hrt : RtPre E.rt S σ0 m0) (hF : fsz ≤ S) (hI : InputIn E S m0) (hdf : m0.df = false)
    {fl : KeccakFlags} {reads : List (K × K)} (hout : OutOk σ0 m0 S (reg m0 .rdi) 216) (hfl : FlagsArg (reg m0 .rsi) fl)
    (hlen : reads.length = 17) (hrd : OutOk σ0 m0 S (reg m0 .rdx) 272) (hl : LimbsAt m0.dmem (reg m0 .rdx) reads)
    (hap : Apart (reg m0 .rdx) 272 (reg m0 .rdi) 216) :
    Eventually E.tr (Ret E.rt S σ0 m0 fl reads) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hrt hF hout hrd hap
  have hgot := hout.2.2.2.1
  have hk : Kp E.rt σ0 m0 m0 := ⟨hdf, ⟨⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, rfl, rfl⟩, fun _ h ↦ .inl h⟩, .refl m0⟩
  have h4 : (entry.envAt k (entryG m0 fsz []) m0).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hodd : oddB.eval (entry.envAt k (entryG m0 fsz []) m0) = fl.odd := oddB_eval (by rw [h4]; exact hfl.1)
  have hval : valB.eval (entry.envAt k (entryG m0 fsz []) m0) = fl.val := valB_eval (by rw [h4]; exact hfl.2)
  have hb2 : (entry.envAt k (entryG m0 fsz []) m0).base 2 = reg m0 .rdx :=
    base_of (r := 1) (entry_regs (labs := []) (lw := []) (ret := 0) (ro := [2])
      (rest := [(Reg64.rdi.idx, 216), (Reg64.rdx.idx, 272)]) (by decide)) (x := (reg m0 .rdx, 272)) rfl
  have hr : ReadsOk (entry.envAt k (entryG m0 fsz []) m0) reads := fun o ho ↦ by
    show (m0.dmem.get? ((entry.envAt k (entryG m0 fsz []) m0).base 2 + BitVec.ofNat 64 o)).getD 0 = _
    rw [hb2, reads_bytes hlen hl ho]
    rfl
  refine walk_chk hE hp hA (cut_in hE hrt.1 hF hI hA rfl rfl _) (cuts := [176]) rfl entry_chk (fun lf h ↦ ?_) fun lf h st1 ⟨hm, hc, hpc⟩ ↦ ?_
  · rcases leafOk_cases h with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  rcases leafOk_cases h with ⟨hs, hex, h⟩ | ⟨hs, h⟩
  · rw [hs] at hpc
    obtain ⟨e1, e2, e3, e4, e5⟩ := ret_done hrt hF hgot hA hk rfl rfl rfl hm hpc hex (by decide) (by decide)
    have hr1 := reg1 hA (n := 216) rfl
    exact .done _ ⟨e1, e2, e3, e4, e5, h.elim (err_res hr hodd hval hc hm hr1) (flat_res hr hodd hval hc hm hr1)⟩
  · rw [hs] at hpc
    have hr0 := reg0 hA (F := fsz) rfl
    obtain ⟨hv, hok, hed, hw, hst, hfi⟩ := leaf_cut hr hodd hval hc hm hr0 h
    exact copy_step hE hp hrt hF hI hgot hv hok (next1 (B := copyC) hA hm hpc (σs := []) (lim := [(0, 0, fsz)]) hed rfl rfl
      cov ⟨kp_leaf hrt hF hgot hA hk rfl rfl rfl hm hw (by decide), hst, hfi⟩)

/-- **`keccak_input` meets its contract** on any run `E`, with 424 bytes of stack. -/
public theorem keccakInput_E {E : RunCfg} (hE : E.Walks) (hp : Placed code k) (hF : 424 ≤ S) : KeccakInputE E E.rt S := by
  intro σ fl reads m0 ⟨hpre, hI⟩
  obtain ⟨hrt, hdf, hout, hfl, hlen, hrd, hl, hap⟩ := hpre
  rw [show Kraken.label! keccakInputLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have h : Eventually E.tr (Ret E.rt S σ m0 fl reads) ⟨m0, Host.addrOf k⟩ :=
    entry_step hE hp hrt hF hI hdf hout hfl hlen hrd hl hap
  refine Eventually.monoR h fun st h ↦ .inl ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  -- The contract's `match` and `ResAt`'s: by cases, not by evaluating the model.
  unfold ResAt at h6
  generalize keccakInputOf fl reads = r at h6 ⊢
  cases r with
  | none => exact h6
  | some lanes => exact h6

/-- **`keccak_input`'s sequential contract** (`KeccakInputSpec`): the program's own run. -/
public theorem keccakInput_spec (hp : Placed code k) (hF : 424 ≤ S) : KeccakInputSpec rt S := by
  intro σ fl reads m0 ⟨hrt, hdf, hout, hfl, hlen, hrd, hl, hap⟩
  rw [show Kraken.label! keccakInputLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have h : Eventually (step1 Host.exe) (Ret rt S σ m0 fl reads) ⟨m0, Host.addrOf k⟩ :=
    entry_step (E := seqCfg rt) (seq_walks rt) hp hrt hF ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial⟩ hdf hout hfl hlen hrd hl hap
  refine h.mono fun st h ↦ .inl ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  unfold ResAt at h6
  generalize keccakInputOf fl reads = r at h6 ⊢
  cases r with
  | none => exact h6
  | some lanes => exact h6

end

#guard_axioms keccakInput_E
#guard_axioms keccakInput_spec

end ProverX64V3Clmul.Execute.KeccakInput
