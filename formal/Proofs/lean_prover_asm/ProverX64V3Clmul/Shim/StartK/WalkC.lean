module

public import ProverX64V3Clmul.Shim.StartK.EntryWalk
public import ProverX64V3Clmul.Shim.StartK.PhaseC
public import ProverX64V3Clmul.Shim.StartK.F1
public import ProverX64V3Clmul.Shim.DecodeOp.Kept.Main
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Shim.StartK.Copy12
import ProverX64V3Clmul.Shim.ProgramOf
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.EntryCuts
public meta import ProverX64V3Clmul.Shim.StartK.Copy12
import ProverAsm.Heavy

/-!
# `start`'s phase C: the instructions' walks

The walks of phase C (`Shim/StartK/EntryCuts.lean`'s cuts `c56`, `vR`, `l59`, `dR`): `vec_with::<Op>`,
the `Vec<Op>`'s copy, the loop over the instruction records calling `decode_op`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (Op)
open ProverAsm.Model.End.Repr (elemAddr)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wC56 := run code jt cutsC c56.i c56.S
sym_walk wVR := run code jt cutsC vR.i vR.S
sym_walk wL59 := run code jt cutsC l59.i
  ((l59.S.withKnownBytes 0 (slot 152) 8 (.var 34)).withKnownBytes 0 (slot 160) 8 (.var 35))
sym_walk wDR := run code jt cutsC dR.i (dR.S.withKnownBytes 0 (slot 152) 8 (.var 34))
sym_walk wX80 := run code jt cutsC x80.i (x80.S.withKnownBytes 0 (slot 152) 8 (.var 34))

/-- The `Vec<Op>`'s pointer and length copied to `152(%rsp)` by the 12-byte copy
(`Shim/StartK/Copy12.lean`), on `vR`'s leaves to `c63` and `l59`. -/
theorem cpVR1 : copyAt wVR.S1 (slot 152) 121 122 = true := by heavy_decide
theorem cpVR2 : copyAt wVR.S2 (slot 152) 121 122 = true := by heavy_decide

/-- `vec_with::<Op>`'s result's words at `16(%rsp)`. -/
def vrM : List (Nat × Nat × Nat) := [(0, 24, 120), (0, 32, 121), (0, 40, 122)]

/-- `decode_op`'s result's words at `16(%rsp)`. -/
def drM : List (Nat × Nat × Nat) :=
  [(0, 24, 125), (0, 32, 126), (0, 40, 127), (0, 48, 128), (0, 56, 129), (0, 64, 130)]

/-- Into `errNames` from `vR`: the status, `vec_with`'s status word's low half. -/
def σVE : List (Nat × Sym) := [(29, .un (.bytes 0 4) .W64 (.var 121))]

/-- The `Vec<Op>` made: its capacity, pointer and length. -/
def σVC : List (Nat × Sym) := [(33, .var 120), (34, .var 121), (35, .var 122)]

/-- Into `l59` from `vR`: the `Vec<Op>`, record `0`'s address, the records' `96 n` bytes. -/
def σVL : List (Nat × Sym) :=
  σVC ++ [(123, .var 101), (124, .bin .add .W64 (.bin .shl .W64 (.var 100) (.lit 5))
    (.bin .mul .W64 (.bin .shl .W64 (.var 100) (.lit 5)) (.lit 2)))]

/-- Into `errOps` from `dR`: the status, the result's word `0`'s high half. -/
def σDE : List (Nat × Sym) := [(29, .un (.bytes 4 4) .W64 (.var 125))]

/-- Past record `j`: the length `j + 1`. -/
def σXC : List (Nat × Sym) := [(35, .bin .add .W64 (.var 35) (.lit 1))]

/-- Into `l59` past record `j`: the length, record `j + 1`'s address, the bytes left. -/
def σXL : List (Nat × Sym) :=
  σXC ++ [(123, .bin .add .W64 (.lit 96) (.var 123)),
    (124, .bin .add .W64 (.lit 18446744073709551520) (.var 124))]

section
variable [Host] {c : SC}

/-! ## Literals -/

theorem ofNat_m1 : BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.ofNat 64 18446744073709551615 :=
  congrArg _ (by norm_num)

/-- A count below `2 ^ 32` is not the word of all ones. -/
theorem ne_m1 {n : Nat} (hn : n < 2 ^ 32) : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (2 ^ 64 - 1) := by
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_ofNat_lt (lt64_of_lt32 hn), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by norm_num : 2 ^ 64 - 1 < 2 ^ 64)] at this
  generalize hN : (2 : Nat) ^ 64 = N at this
  have h33 : 2 ^ 33 ≤ N := by rw [← hN]; norm_num
  omega

/-- A ghost tested against the word of all ones. -/
theorem cmp_m1 {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 18446744073709551615)).eval env = b) :
    env.vars j = BitVec.ofNat 64 (2 ^ 64 - 1) ↔ b = true := by
  rw [← h, ofNat_m1]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq]

/-- `(n << 5) + (n << 5) · 2`, as `.LBB19_56` computes the records' bytes. -/
theorem off96 {n : Nat} (hn : n < 2 ^ 32) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (96 * (n - 0)) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  have h64 : n < 2 ^ 64 := lt64_of_lt32 hn
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h64]
  generalize hN : (2 : Nat) ^ 64 = N
  have h38 : 2 ^ 38 ≤ N := by rw [← hN]; norm_num
  have e2 : 2 % N = 2 := Nat.mod_eq_of_lt (by omega)
  rw [e2]
  have : n * 2 ^ 5 < 2 ^ 37 := by omega
  rw [Nat.mod_eq_of_lt (by omega : n * 2 ^ 5 < N), Nat.mod_eq_of_lt (by omega : n * 2 ^ 5 * 2 < N),
    Nat.mod_eq_of_lt (by omega : n * 2 ^ 5 + n * 2 ^ 5 * 2 < N),
    Nat.mod_eq_of_lt (by omega : 96 * (n - 0) < N)]
  omega

/-- The status `4` at a word's low half. -/
theorem low32_four {d : DataMem} {a x : BitVec 64}
    (hx : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i))
    (h4 : BytesAt d a [4, 0, 0, 0]) : x.toNat % 2 ^ 32 = 4 := by
  rw [← word_low32 hx, word_low32 (x := 4#64) fun i hi ↦ by
    rw [h4 i (by simpa using hi)]
    interval_cases i <;> rfl]
  rfl

/-! ## From `c56` -/

/-- **`c56`'s walk**: `vec_with::<Op>` for the instructions' count, its return at `vR`. -/
theorem stepC56 (h : SHyp c) (hp : Placed code c.k)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S) {Q : MachineState → Prop}
    (kV : ∀ g s, AtS c vR (PVR c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨hb, hN, hg⟩ := hA.p
  have henv : (c56.envAt c.k g s.data).vars = g := rfl
  have hb0 : (c56.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  refine At2.walk hp hA wC56 ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hrsi : reg s1.data .rsi = g 100 := hm.regs .rsi (.var 100) (by decide +kernel)
  refine (vw_call h (by decide) hvw rfl rfl rfl hA hb (fun r b n h6 hr ↦ absurd (regions_lt hr)
      (by show ¬ r < 6; omega)) hm hpc (lim := dirty0) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl (σs := []) (res := []) (resM := vrM)
      (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
      fun d2 new hb2 hfr hblk _ hout ↦ ?_).bind fun s2 h2 ↦ kV _ s2 h2
  have hgk : ∀ k, k ≠ 120 → k ≠ 121 → k ≠ 122 → gC [] [] vrM (c56.envAt c.k g s.data) d2 k = g k :=
    fun k h1 h2 h3 ↦ by rw [gCsv rfl (by simp [vrM, h1.symm, h2.symm, h3.symm])]; rfl
  have hw : ∀ k o, (0, o, k) ∈ vrM → gC [] [] vrM (c56.envAt c.k g s.data) d2 k =
      word d2.dmem (c.base + BitVec.ofNat 64 o) := fun k o hk ↦ by
    simp only [vrM, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rw [gC_mem rfl rfl, hb0]
  have h100 : g 100 = BitVec.ofNat 64 c.A.instructions.length := hg.1 0 (by decide)
  have hlt := instrs_lt h
  have h8 : c.base + BitVec.ofNat 64 24 + 8#64 = c.base + BitVec.ofNat 64 32 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Repr.addr_add]
  have h16 : c.base + BitVec.ofNat 64 24 + 16#64 = c.base + BitVec.ofNat 64 40 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Repr.addr_add]
  have e120 := hw 120 24 (by simp [vrM])
  have e121 := hw 121 32 (by simp [vrM])
  have e122 := hw 122 40 (by simp [vrM])
  rw [← h8] at e121
  rw [← h16] at e122
  rw [hrsi, h100] at hout
  have e30 := hgk 30 (by decide) (by decide) (by decide)
  have e31 := hgk 31 (by decide) (by decide) (by decide)
  have e32 := hgk 32 (by decide) (by decide) (by decide)
  refine ⟨new, by rw [e30, e31]; exact hb2, ?_, hg.congr fun k h1 h2 ↦ hgk k (by omega) (by omega)
    (by omega), ?_⟩
  · refine (NamesVec.frame hN (fun i hi ↦ ?_) fun p hp hm0 ↦ by
      rw [hb2.2.2.1 p hp hm0, hb.2.2.1 p hp hm0]).congr fun k h1 h2 ↦ hgk k (by omega) (by omega)
      (by omega)
    have h30 : (g 30).toNat = c.A.names.length := hN.2.1
    have hn0 : (g 30).toNat ≠ 0 := by omega
    have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
      (by simp [vecBlock, hn0]) i (by simp only; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · rcases hout with ⟨h1, h2, h3, hrf⟩ | ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, h6, h7⟩⟩
    · exact .inl ⟨by rw [e120]; exact h1, by rw [← h8]; exact h2, h3, hrf (by rw [toNat_ofNat_lt (lt64_of_lt32 hlt)]; omega)⟩
    · rw [toNat_ofNat_lt (lt64_of_lt32 hlt)] at h3
      exact .inr ⟨by rw [e120]; exact h1, by rw [e122]; exact h2,
        .inl ⟨h3, by rw [e121]; exact h4, h5⟩⟩
    · rw [toNat_ofNat_lt (lt64_of_lt32 hlt)] at h3 h6 h7
      exact .inr ⟨by rw [e120]; exact h1, by rw [e122]; exact h2,
        .inr ⟨h3, by rw [e121]; exact h4, by rw [e121]; exact h5, h6, by rw [e121]; exact h7⟩⟩

/-! ## From `vR` -/

/-- **The `Vec<Op>`'s pointer and length** at a leaf of `vR`'s walk that copied them. -/
theorem vr_opsPL {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c vR (PVR c) g s)
    {S : SState} {s1 : MachineState} (hm : Match (vR.envAt c.k g s.data) S s1.data)
    (hc : copyAt S (slot 152) 121 122 = true) :
    OpsPL c s1.data.dmem (gOf σVC (vR.envAt c.k g s.data)) := by
  obtain ⟨h1, h2⟩ := copy12_of_match hm (base0 rfl hA.fixed s.data _) (by decide) hc
  exact fun i hi ↦ ⟨h1 i hi, h2 i hi⟩

/-- **The instructions' loop's facts with no record decoded**, past `vR`: the `Vec<Op>` made
(capacity the count of records, length `0`), at a leaf of `vR`'s walk. -/
theorem vr_ops0 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState} {new : List HeapBlock}
    (hN : NamesVec c s.data.dmem g c.A.names) (hg : GA c 8 8 g)
    (h120 : g 120 = BitVec.ofNat 64 c.A.instructions.length) (h122 : g 122 = 0#64)
    (hv : (c.A.instructions.length = 0 ∧ g 121 = 8#64 ∧ new = []) ∨
      (c.A.instructions.length ≠ 0 ∧ g 121 ≠ 0#64 ∧ (g 121).toNat % 8 = 0 ∧
        48 * c.A.instructions.length + 8 ≤ 2 ^ 63 ∧ new = [(g 121, 48 * c.A.instructions.length)]))
    {d : MachineData} {g' : Nat → BitVec 64}
    (hg' : ∀ k, k < 33 ∨ 99 < k ∧ k < 116 → g' k = g k) (h33 : g' 33 = g 120)
    (h34 : g' 34 = g 121) (h35 : g' 35 = g 122)
    (hb1 : SBase c (vecBlock 16 (g 30).toNat (g 31).toNat ++ new) d)
    (hag : AgreeAt s.data.dmem d.dmem (g 31) (16 * c.A.names.length))
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d.dmem.get? p = s.data.dmem.get? p)
    (hpl : OpsPL c d.dmem g') : OpsJ c d g' 0 [] := by
  have hlt := instrs_lt h
  have e33 : (g' 33).toNat = c.A.instructions.length := by
    rw [h33, h120, toNat_ofNat_lt (lt64_of_lt32 hlt)]
  have hnb : nameOpBlocks g' = vecBlock 16 (g 30).toNat (g 31).toNat ++ new := by
    unfold nameOpBlocks
    rw [hg' 30 (by omega), hg' 31 (by omega), e33, h34]
    congr 1
    rcases hv with ⟨h0, -, rfl⟩ | ⟨h0, -, -, -, rfl⟩
    · simp [vecBlock, h0]
    · simp [vecBlock, h0]
  have h32 : (2 : Nat) ^ 32 * 48 + 8 ≤ 2 ^ 63 := by norm_num
  refine ⟨by simp, rfl, by rw [hnb]; exact hb1,
    (hN.frame hag hR).congr fun k h1 h2 ↦ hg' k (by omega),
    hg.congr fun k h1 h2 ↦ hg' k (by omega), e33, ?_, ⟨by rw [h35, h122]; rfl, ?_, by simp⟩, hpl⟩
  · rcases hv with ⟨h0, -⟩ | ⟨-, -, -, h4, -⟩
    · rw [h0]; norm_num
    · exact h4
  · refine ⟨Nat.zero_le _, by rw [e33]; omega, ?_, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    · rw [h34]
      rcases hv with ⟨-, h8, -⟩ | ⟨-, h0, -⟩
      · rw [h8]; decide
      · exact fun e ↦ h0 (BitVec.eq_of_toNat_eq e)
    · rw [h34]
      rcases hv with ⟨-, h8, -⟩ | ⟨-, -, h8, -⟩
      · rw [h8]; decide
      · exact h8

/-- **`vR`'s walk**: `ALLOC_FAILED` to `errNames`; no instruction to `c63`; else to `l59`. -/
theorem stepVR (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kE : ∀ g s, AtS c errNames (PErrNames c) g s → Eventually (step1 Host.exe) Q s)
    (kC : ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s)
    (kL : ∀ g s, AtS c l59 (PL59 c 0 []) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c vR (PVR c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : vR.rs.take 6 = baseRs := rfl
  obtain ⟨new, hb, hN, hg, hv⟩ := hA.p
  have henv : (vR.envAt c.k g s.data).vars = g := rfl
  have h100 : g 100 = BitVec.ofNat 64 c.A.instructions.length := hg.1 0 (by decide)
  have hlt := instrs_lt h
  have hgL : ∀ σs : List (Nat × Sym), (∀ q ∈ σs, q.1 < 30 ∨ 32 < q.1 ∧ q.1 < 100 ∨ 115 < q.1) →
      NamesVec c s.data.dmem (gOf σs (vR.envAt c.k g s.data)) c.A.names ∧
        GA c 8 8 (gOf σs (vR.envAt c.k g s.data)) := fun σs hσ ↦
    ⟨hN.congr fun k h1 h2 ↦ by
        rw [gOfN (lookupNone fun q hq ↦ by have := hσ q hq; omega)]; rfl,
      hg.congr fun k h1 h2 ↦ by
        rw [gOfN (lookupNone fun q hq ↦ by have := hσ q hq; omega)]; rfl⟩
  refine At2.walk hp hA wVR ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `ALLOC_FAILED`: to `errNames`.
    have hfail := (cmp_m1 hc.1).mpr rfl
    obtain ⟨-, h4, rfl, hrf⟩ : g 120 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
        BytesAt s.data.dmem (c.base + BitVec.ofNat 64 32) [4, 0, 0, 0] ∧ new = [] ∧ Host.refuses := by
      rcases hv with hv | ⟨h1, -⟩
      · exact hv
      · exact absurd (h1.symm.trans hfail) (ne_m1 hlt)
    have hb0 : (vR.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
    have hk := hA.m.known (slotW 24 (.var 121)) (by decide +kernel)
    have h121 : (g 121).toNat % 2 ^ 32 = 4 := low32_four (fun i hi ↦ by
      have := hk i (by simp [slotW]; omega)
      simp only [slotW, hb0, slot] at this
      rw [Repr.addr_add, show 32 + i = 24 + 8 + i by omega]
      exact this) h4
    rw [List.append_nil] at hb
    have h29 : (gOf σVE (vR.envAt c.k g s.data) 29).toNat = ProverAsm.Model.Shim.allocFailed := by
      show (Sym.bytesOf (g 121) 0 4).toNat = 4
      rw [Sym.bytesOf, BitVec.toNat_ofNat]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
      exact h121
    refine kE _ s1 (edge_step h hrs hA hb hm hpc (B := errNames) (σs := σVE) (p := 6)
      (lim := dirty0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hb1 _ ↦ ⟨[true, false], ProverAsm.Model.Shim.allocFailed, ⟨leads_ops_fail h, fun _ ↦ hrf⟩, h29,
        by decide, hb1⟩)
  · -- No instruction: to `c63`.
    have hn0 : c.A.instructions.length = 0 := by
      have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 100) (.var 100)) (.lit 0)).eval
          (vR.envAt c.k g s.data) = true := hc.1
      rw [ev_eqlit0, decide_eq_true_iff] at e
      have e' : g 100 = 0#64 := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at e
        exact e
      rw [h100] at e'
      exact (ofNat_eq0_iff (lt64_of_lt32 hlt)).mp e'
    obtain ⟨h120, h122, hv0⟩ : g 120 = BitVec.ofNat 64 c.A.instructions.length ∧ g 122 = 0#64 ∧ _ := by
      rcases hv with ⟨h1, -⟩ | hv
      · exact absurd ((cmp_m1 hc.2.1).mp h1) (by decide)
      · exact hv
    have hnil : c.A.instructions = [] := List.length_eq_zero_iff.mp hn0
    refine kC _ s1 (edge_step h hrs hA hb hm hpc (B := c63) (σs := σVC) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ⟨[], by rw [hnil]; rfl, ?_⟩)
    have h0 := vr_ops0 h hN hg h120 h122 (by
        rcases hv0 with hv0 | ⟨h0, -⟩
        · exact .inl hv0
        · exact absurd hn0 h0) (g' := gOf σVC (vR.envAt c.k g s.data))
      (fun k hk ↦ by
        rw [gOfN (lookupNone fun q hq ↦ by
          simp only [σVC, List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> (dsimp only; omega))]
        rfl) rfl rfl rfl
      hb1 (fun i hi ↦ ?_) (fun p hp hm0 ↦ by rw [hb1.2.2.1 p hp hm0, hb.2.2.1 p hp hm0])
      (vr_opsPL hA hm cpVR1)
    · rwa [hn0]
    · have hn0' : c.A.names.length ≠ 0 := by omega
      have hmem : (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat) ∈
          vecBlock 16 (g 30).toNat (g 31).toNat ++ new := by
        rw [hN.2.1]; simp [vecBlock, hn0']
      have := todo_same h hrs hA hb (by decide +kernel) hsame hmem (i := i)
        (by simp only; rw [hN.2.1]; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · -- To the loop's head.
    have hn0 : c.A.instructions.length ≠ 0 := by
      have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 100) (.var 100)) (.lit 0)).eval
          (vR.envAt c.k g s.data) = false := hc.1
      rw [ev_eqlit0, decide_eq_false_iff_not] at e
      intro h0
      apply e
      show BinOp.apply .and .W64 (g 100) (g 100) = 0#64
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [h100, h0]
    obtain ⟨h120, h122, hv0⟩ : g 120 = BitVec.ofNat 64 c.A.instructions.length ∧ g 122 = 0#64 ∧ _ := by
      rcases hv with ⟨h1, -⟩ | hv
      · exact absurd ((cmp_m1 hc.2.1).mp h1) (by decide)
      · exact hv
    refine kL _ s1 (edge_step h hrs hA hb hm hpc (B := l59) (σs := σVL) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ⟨Nat.pos_of_ne_zero hn0, ?_,
        ?_, ?_⟩)
    · refine vr_ops0 h hN hg h120 h122 (by
          rcases hv0 with ⟨h0, -⟩ | hv0
          · exact absurd h0 hn0
          · exact .inr hv0) (g' := gOf σVL (vR.envAt c.k g s.data))
        (fun k hk ↦ by
          rw [gOfN (lookupNone fun q hq ↦ by
            simp only [σVL, σVC, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
              or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))]
          rfl)
        rfl rfl rfl hb1 (fun i hi ↦ ?_) (fun p hp hm0 ↦ by rw [hb1.2.2.1 p hp hm0, hb.2.2.1 p hp hm0])
        (vr_opsPL hA hm cpVR2)
      by_cases hn0' : c.A.names.length = 0
      · omega
      have hmem : (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat) ∈
          vecBlock 16 (g 30).toNat (g 31).toNat ++ new := by
        rw [hN.2.1]; simp [vecBlock, hn0']
      have := todo_same h hrs hA hb (by decide +kernel) hsame hmem (i := i)
        (by simp only; rw [hN.2.1]; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · show g 101 = _
      rw [hg.2 0 (by decide)]
      simp [SC.aptr, areaPtr, SC.cnt, SC.ptr, hdrW, hn0]
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 100) (BitVec.ofNat 64 5))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 100) (BitVec.ofNat 64 5))
          (BitVec.ofNat 64 2)) = _
      rw [h100]
      exact off96 hlt


/-! ## From `l59`: `decode_op` -/

/-- `decode_op`'s frame: the `88` bytes below the call's RSP and its return address are the
entry's stack. -/
theorem dofr_scratch (h : SHyp c) (hS : 88 ≤ c.S) {a : BitVec 64}
    (ha : InRange (c.base - BitVec.ofNat 64 88) 96 a) : scratchRet c.m0 (c.S + fsz) a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  have h88 : (c.base - BitVec.ofNat 64 88).toNat = c.base.toNat - 88 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [← stack_scratch h, inRange_iff (by omega), hl]
  rw [inRange_iff (by omega), h88] at ha
  omega

/-- `decode_op`'s frame below the call's RSP is the callees' stack. -/
theorem dofr_below (h : SHyp c) (hS : 88 ≤ c.S) {a : BitVec 64}
    (ha : InRange (c.base - BitVec.ofNat 64 88) 88 a) :
    InRange (c.base - BitVec.ofNat 64 c.S) c.S a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have h88 : (c.base - BitVec.ofNat 64 88).toNat = c.base.toNat - 88 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS' : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by omega), hS']
  rw [inRange_iff (by omega), h88] at ha
  omega

/-- Two ranges, one in the entry's stack, the other none of it. -/
theorem apart_stack {x y : BitVec 64} {n n' : Nat} (hx : NoWrap x n) (hy : NoWrap y n')
    (hn : 0 < n) (hn' : 0 < n') (hs : ∀ a, InRange x n a → scratchRet c.m0 (c.S + fsz) a)
    (hy' : ∀ i < n', ¬ scratchRet c.m0 (c.S + fsz) (y + BitVec.ofNat 64 i)) : Apart x n y n' :=
  apart_of_bytes hx hy hn hn' fun i hi hin ↦ hy' i hi (hs _ hin)

/-- **A frame byte past `decode_op`'s result** is as the callee found it. -/
theorem dop_frame (h : SHyp c) {d1 d2 : MachineData}
    (hso : SameOutside d1.dmem d2.dmem (fun a ↦ InRange (c.base + BitVec.ofNat 64 24) 48 a ∨
      InRange (c.base - BitVec.ofNat 64 c.S) c.S a)) {o : Nat} (ho : 72 ≤ o) (ho' : o < fsz + 8) :
    d2.dmem.get? (c.base + BitVec.ofNat 64 o) = d1.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hx : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have h24 : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hS' : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine hso _ fun hx' ↦ ?_
  rcases hx' with hx' | hx'
  · rw [inRange_iff (by omega), h24, hx] at hx'; omega
  · rw [inRange_iff (by omega), hS', hx] at hx'; omega

/-- **`l59`'s walk**: `decode_op` on record `j`, its return at `dR`. -/
theorem stepL59 (h : SHyp c) (hp : Placed code c.k)
    (hdo : ∃ kd, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code kd ∧
      Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op" = Host.addrOf kd)
    (hS : 88 ≤ c.S) {Q : MachineState → Prop} {j : Nat} {ps : List Op}
    (kD : ∀ g s, AtS c dR (PDR c j ps) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c l59 (PL59 c j ps) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : l59.rs.take 6 = baseRs := rfl
  obtain ⟨hj, hJ, h123, h124⟩ := hA.p
  obtain ⟨hmp, hlen, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  obtain ⟨kd, hkd, hlab⟩ := hdo
  have hb0 : (l59.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (l59.envAt c.k g s.data)
      ((l59.S.withKnownBytes 0 (slot 152) 8 (.var 34)).withKnownBytes 0 (slot 160) 8 (.var 35))
      s.data :=
    (hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1).withKnownBytes
      fun i hi ↦ by rw [hb0]; exact (hpl i hi).2
  refine walk_then hp wL59 hA.wf ⟨rfl, trivial⟩ hA.pc hm0 ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wL59.S0 dirty0 = true := by decide +kernel
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv, hth⟩, hin1, hhole1, hag1⟩ := hb1
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 (A := l59) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 :=
    leaf_ptr0 rfl hA.fixed hm (r := .rdi) (o := 24) (by decide +kernel)
  have hrsi : reg s1.data .rsi = BitVec.ofNat 64 (c.pI + 96 * j) :=
    (hm.regs .rsi (.var 123) (by decide +kernel)).trans h123
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  obtain ⟨-, -, hrlast⟩ := instr_byte h hj (t := 0) (by decide)
  have hrec : ∀ t < 96, c.R (BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 t) ∧
      (s1.data.dmem.get? (BitVec.ofNat 64 (c.pI + 96 * j) + BitVec.ofNat 64 t)).isSome := fun t ht ↦ by
    obtain ⟨hR, hm0', -⟩ := instr_byte h hj ht
    exact ⟨hR, by rw [hin1 _ hR hm0']; exact hm0'⟩
  have hrnw : NoWrap (BitVec.ofNat 64 (c.pI + 96 * j)) 96 := by
    unfold NoWrap
    rw [toNat_ofNat_lt (by omega)]
    omega
  obtain ⟨hmo, hnwo, -, -, -⟩ :=
    objFrame h hn hk1 hrsp (o := 24) (n := 48) (by decide) (by decide) (by decide)
  have htabr : ((Kraken.label! DecodeOp.tableLabel).toBitVec, 24) ∈ staticsIn c.m0.dmem := by
    simp [staticsIn, staticRegions, startRo]
  have hfb : DecodeOp.fbase s1.data = c.base - BitVec.ofNat 64 88 := by
    unfold DecodeOp.fbase; rw [hrsp]
  have hfbnw : NoWrap (c.base - BitVec.ofNat 64 88) 96 := by
    unfold NoWrap
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hout : ∀ a, InRange (c.base + BitVec.ofNat 64 24) 48 a → scratchRet c.m0 (c.S + fsz) a :=
    fun a ha ↦ frame_scratch h (inFrameOf h (o := 24) (n := 48) (by decide) (by decide) ha)
  have hrecS : ∀ i < 96, ¬ scratchRet c.m0 (c.S + fsz) (BitVec.ofNat 64 (c.pI + 96 * j) +
      BitVec.ofNat 64 i) := fun i hi ↦ (h.areas _ (hrec i hi).1).2.1
  have htabS : ∀ i < 24, ¬ scratchRet c.m0 (c.S + fsz) (DecodeOp.tab + BitVec.ofNat 64 i) :=
    fun i hi ↦ (static_byte h htabr hi).2.2.1
  have htabnw : NoWrap DecodeOp.tab 24 := (h.statics.2.2.1 _ htabr).1
  have hpre : DecodeOp.Pre kd s1.data := by
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono (rtpre_of h hn hk1 hrsp).1 hS,
      by show Mapped _ (reg s1.data .rdi) 48; rw [hrdi]; exact hmo,
      by show NoWrap (reg s1.data .rdi) 48; rw [hrdi]; exact hnwo,
      fun i hi ↦ by show (s1.data.dmem.get? (reg s1.data .rsi + _)).isSome; rw [hrsi]; exact (hrec i hi).2,
      by show NoWrap (reg s1.data .rsi) 96; rw [hrsi]; exact hrnw,
      (h.statics.2.1 _ hag1.1).2.2.2.2.2.2.2.2.1 kd hkd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfb]
      show Apart _ _ (reg s1.data .rdi) 48
      rw [hrdi]
      have h88 : (c.base - BitVec.ofNat 64 88).toNat = c.base.toNat - 88 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have h24 : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
        toNat_add_ofNat _ _ (by omega)
      unfold Apart
      rw [h88, h24]
      have hfs : DecodeOp.frameSize = 88 := rfl
      omega
    · rw [hfb]
      show Apart _ _ (reg s1.data .rsi) 96
      rw [hrsi]
      exact apart_stack hfbnw hrnw (by decide) (by decide) (fun a ha ↦ dofr_scratch h hS ha) hrecS
    · rw [hfb]
      exact apart_stack hfbnw htabnw (by decide) (by decide) (fun a ha ↦ dofr_scratch h hS ha) htabS
    · show Apart (reg s1.data .rdi) 48 (reg s1.data .rsi) 96
      rw [hrdi, hrsi]
      exact apart_stack hnwo hrnw (by decide) (by decide) hout hrecS
    · show Apart (reg s1.data .rdi) 48 _ 24
      rw [hrdi]
      exact apart_stack hnwo htabnw (by decide) (by decide) hout htabS
  have hspec : Spec (Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op")
      (DecodeOp.Pre kd) DecodeOp.Post := by
    rw [hlab]; exact DecodeOp.decode_op_contract hkd
  refine (call_step h hrs rfl hA (fun r b n h6 hr ↦ absurd (regions_lt hr) (by
      show ¬ r < 6; omega)) hm hpc (todo := nameOpBlocks g) hn hth hk1 hrsp hspec hpre rfl
    (σs := []) (res := []) (resM := drM) (lim := dirty0) (clim := [(0, 24, 72)])
    (G := fun _ ↦ False) (fun _ h ↦ h.elim) (by decide +kernel) (by decide) rfl rfl
    (by decide +kernel) fun s2 hq ↦ ?_).bind fun s2 h2 ↦ kD _ s2 h2
  unfold DecodeOp.Post at hq
  obtain ⟨hsv, hso, hwk, hst⟩ := hq
  have hWF : ∀ a, InRange (reg s1.data .rdi) 48 a → InRange c.base (fsz + 8) a := fun a ha ↦
    inFrameOf h (o := 24) (n := 48) (by decide) (by decide) (by rw [← hrdi]; exact ha)
  have hso' : SameOutside s1.data.dmem s2.data.dmem
      (fun a ↦ InRange (c.base + BitVec.ofNat 64 24) 48 a ∨
        InRange (c.base - BitVec.ofNat 64 c.S) c.S a) :=
    hso.mono fun a ha ↦ ha.elim (fun ha ↦ .inl (by rw [← hrdi]; exact ha)) fun ha ↦
      .inr (dofr_below h hS (by rw [← hfb]; exact ha))
  have hrp : RtPost c.rt c.S σ σ (InRange (reg s1.data .rdi) 48) s1.data s2.data :=
    rtPost_pure h hn hk1 hrsp (fun a ha ↦ writable_inFrame h (hWF a ha)) hsv
      (hso'.mono fun a ha ↦ ha.elim (fun ha ↦ .inl (by rw [hrdi]; exact ha)) fun ha ↦
        .inr (by unfold scratch; rw [hrsp]; exact ha))
  refine ⟨σ, _, hrp, fun a ha ↦ .inl ?_, fun a ha ↦ .inl ha,
    fun b hbm ↦ ⟨(ht.2 b hbm).1, fun i hi hwi ↦
      (held_inFrame h (hWF _ hwi)).not_fresh ((ht.2 b hbm).2.1 i hi)⟩, fun hn2 hth2 htt _ ↦ ?_⟩
  · refine ⟨(0, 24, 72), List.mem_singleton_self _, c.base, fsz + 8,
      base0 rfl hA.fixed s.data _, ?_⟩
    have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
      toNat_add_ofNat _ _ (by omega)
    rw [hrdi, inRange_iff (by omega), hx] at ha
    exact ⟨by simp only; omega, by simp only; omega⟩
  -- What the call kept.
  have hkeep : ∀ a, ¬ InRange c.base (fsz + 8) a → ¬ c.Below a →
      s2.data.dmem.get? a = s1.data.dmem.get? a := fun a h1 h2 ↦
    hso' a fun hx ↦ hx.elim (fun hx ↦ h1 (hWF a (by rw [hrdi]; exact hx))) h2
  have hR2 : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = c.m0.dmem.get? p :=
    fun p hp hm0 ↦ by
      rw [hkeep p (fun hf ↦ (h.areas p hp).2.1 (frame_scratch h hf))
        fun hb' ↦ (h.areas p hp).2.1 ((stack_scratch h).mp (below_stack h hb'))]
      exact hin1 p hp hm0
  have hblk : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
      s2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hbm i hi ↦ by
      have hfr := (ht.2 b hbm).2.1 i hi
      rw [hkeep _ (fun hf ↦ (held_inFrame h hf).not_fresh hfr) fun hb' ↦ below_not_fresh h hb' hfr]
      exact todo_same h hrs hA hb (by decide +kernel) hsame hbm hi
  have hhole2 : HoleKept s1.data s2.data := fun p _ hp ↦
    Option.isNone_iff_eq_none.mpr (hwk.1 p hp)
  have hb2 : SBase c (nameOpBlocks g) s2.data :=
    ⟨hwk.2.trans hdf1, ⟨σ, hn2, TodoOk.self (htt (TodoOk.self ht)), hlv, hth2⟩, hR2,
      hhole1.trans hhole2, agree_post h hn hrsp hrp
        (fun a ha ↦ .inl (writable_inFrame h (hWF a ha))) hag1⟩
  have hgk : ∀ k, k < 125 → gC [] [] drM (l59.envAt c.k g s.data) s2.data k = g k :=
    fun k hk ↦ by rw [gCsv rfl (by simp [drM]; omega)]; rfl
  have hpl2 : OpsPL c s2.data.dmem g := fun i hi ↦ by
    have hfw : ∀ o, o < 16 → findWrite 0 (slot 152 + o) wL59.S0.mem = none := by decide +kernel
    have hs1 : ∀ o, o < 16 → s1.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 152 + o)) := fun o ho ↦ by
      rw [hm.mem 0 c.base (fsz + 8) (base0 rfl hA.fixed s.data _) _ (by simp only [slot, fsz]; omega)]
      unfold memByte
      rw [hfw o ho]
      rfl
    refine ⟨?_, ?_⟩
    · rw [dop_frame h hso' (by simp only [slot]; omega) (by simp only [slot]; omega), hs1 i (by omega)]
      exact (hpl i hi).1
    · rw [dop_frame h hso' (by simp only [slot]; omega) (by simp only [slot]; omega),
        show slot 160 + i = slot 152 + (8 + i) by simp only [slot]; omega, hs1 _ (by omega),
        show slot 152 + (8 + i) = slot 160 + i by simp only [slot]; omega]
      exact (hpl i hi).2
  have hN2 : NamesVec c s2.data.dmem g c.A.names := by
    refine hN.frame (fun i hi ↦ ?_) fun p hp hm0 ↦ by rw [hR2 p hp hm0, hb.2.2.1 p hp hm0]
    have hn0 : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
    have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
      (by simp [nameOpBlocks, vecBlock, hn0]) i (by simp only; rw [hN.2.1]; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hov2 : OpsVec s2.data.dmem g ps := hov.frame fun h0 i hi ↦ by
    have := hblk (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat)
      (by simp [nameOpBlocks, vecBlock, h0]) i hi
    exact this
  refine ⟨⟨hj, OpsJ.congr ⟨hmp, hlen, hb2, hN2, hg, h33, hcap, hov2, hpl2⟩ fun k hk ↦ hgk k (by omega),
    by rw [hgk 123 (by decide)]; exact h123, by rw [hgk 124 (by decide)]; exact h124⟩, hj, ?_⟩
  have hw12 : (List.range 12).map (DecodeOp.w s1.data) = c.A.instructions[j] := by
    unfold DecodeOp.w DecodeOp.recA
    exact (congrArg (fun a ↦ (List.range 12).map (fieldOf s1.data.dmem a)) hrsi).trans
      (instr_rec h (fun p hp hm0 ↦ hin1 p hp hm0) hj)
  have := hst
  rw [hw12] at this
  unfold DecodeOp.out at this
  rw [show s1.data.regs.get64 .rdi = reg s1.data .rdi from rfl, hrdi] at this
  exact this

/-! ## From `dR`: `decode_op`'s result -/

/-- A frame byte a leaf does not write is as at the cut. -/
theorem leaf_frame {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {o : Nat}
    (ho : o < fsz + 8) (hf : findWrite 0 o S.mem = none) :
    s1.data.dmem.get? (c.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.base + BitVec.ofNat 64 o) := by
  rw [hm.mem 0 c.base (fsz + 8) (base0 hA0 hA.fixed s.data _) _ ho]
  unfold memByte
  rw [hf]
  rfl

/-- **`decode_op`'s result's bytes** at a cut whose words `16(%rsp)` to `56(%rsp)` are ghosts `125`
to `130`. -/
theorem res_bytes {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 fsz c.Out H A P g s (rtRel c.σ₀.own))
    (hw : ∀ k < 6, slotW (16 + 8 * k) (.var (125 + k)) ∈ A.S.known) :
    ∀ i < 48, s.data.dmem.get? (c.base + BitVec.ofNat 64 (24 + i)) =
      some (byteOf (g (125 + i / 8)) (i % 8)) := by
  intro i hi
  have hk := hA.m.known _ (hw (i / 8) (by omega)) (i % 8) (by simp only [slotW]; omega)
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have e : c.base + BitVec.ofNat 64 (24 + i) = (A.envAt c.k g s.data).base 0 +
      BitVec.ofNat 64 ((slotW (16 + 8 * (i / 8)) (.var (125 + i / 8))).off + i % 8) := by
    rw [hb]; simp only [slotW, slot]; congr 2; omega
  rw [e]
  exact hk

theorem wordOf_split (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

/-- The tag byte and the `u32` at `4` of a value of a ghost's bytes. -/
theorem res_fields {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) :
    DecodeOp.byteAt d a 0 = x.toNat % 256 ∧ DecodeOp.u32At d a 4 = x.toNat / 2 ^ 32 := by
  refine ⟨?_, ?_⟩
  · unfold DecodeOp.byteAt
    rw [h 0 (by decide), Option.getD_some, byteOf_mod]
    simp
  · have h8 := word_bytes h
    rw [show (8 : Nat) = 4 + 4 from rfl, wordOf_split] at h8
    have hlt : wordOf d a 4 < 256 ^ 4 := ProverX64V3Clmul.Shim.Drop.Hints.wordOf_lt d a 4
    unfold DecodeOp.u32At
    omega

/-- The test of a ghost's low byte against `0xff`. -/
theorem cmp_ff (env : Env) (j : Nat) :
    (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var j)))
      (.lit 18446744073709551615)).eval env = decide ((env.vars j).toNat % 256 = 255) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, UnOp.apply, low, Sym.bytesOf]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, NativeRustcX64.Sym.ext,
    Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have e : (18446744073709551615 : Nat) % 2 ^ 64 % 2 ^ 8 = 255 := by norm_num
  rw [e]
  generalize (env.vars j).toNat = v
  simp only [Nat.reducePow]
  omega

/-- An `Op`'s tag byte. -/
theorem opAt_tag {d : DataMem} {a : BitVec 64} {op : Op} (h : DecodeOp.OpAt d a op) :
    DecodeOp.byteAt d a 0 < 6 := by
  cases op <;> simp only [DecodeOp.OpAt] at h <;> omega

/-- `(j + 2 j) << 4`, slot `j`'s offset. -/
theorem off48_eval (env : Env) {j : Nat} (hj : j < 2 ^ 32)
    (h35 : env.vars 35 = BitVec.ofNat 64 j) : off48.eval env = BitVec.ofNat 64 (48 * j) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 35)
    (BinOp.apply .mul .W64 (env.vars 35) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  rw [h35]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  have h64 : j < 2 ^ 64 := lt64_of_lt32 hj
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h64]
  generalize hN : (2 : Nat) ^ 64 = N
  have h40 : 2 ^ 40 ≤ N := by rw [← hN]; norm_num
  have e2 : 2 % N = 2 := Nat.mod_eq_of_lt (by omega)
  rw [e2, Nat.mod_eq_of_lt (by omega : j * 2 < N), Nat.mod_eq_of_lt (by omega : j + j * 2 < N),
    Nat.mod_eq_of_lt (by omega : (j + j * 2) * 2 ^ 4 < N), Nat.mod_eq_of_lt (by omega : 48 * j < N)]
  omega

/-- Slot `j`'s address: the buffer's, `48 j` on. -/
def σDX : List (Nat × Sym) := [(131, .bin .add .W64 (.var 34) off48)]

/-- **Slot `j` of the instructions' buffer**: in `start`'s block, not wrapping. -/
theorem oslot_facts {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    (hb : SBase c (nameOpBlocks g) d) (hj : j < (g 33).toNat) :
    NoWrap (g 34 + BitVec.ofNat 64 (48 * j)) 48 ∧
      (g 34 + BitVec.ofNat 64 (48 * j)).toNat = (g 34).toNat + 48 * j ∧
      ∀ i < 48, InTodo (nameOpBlocks g) (g 34 + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 i) := by
  have hn0 : (g 33).toNat ≠ 0 := by omega
  have hmem : (g 34, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
    have : (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
      simp [nameOpBlocks, vecBlock, hn0]
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  obtain ⟨-, ⟨σ, hn, ht, -⟩, -⟩ := hb
  have hnw := (hn.2.1.2.2 _ (ht.2 _ hmem).1).2.1
  unfold NoWrap at hnw
  have e : (g 34 + BitVec.ofNat 64 (48 * j)).toNat = (g 34).toNat + 48 * j :=
    toNat_add_ofNat _ _ (by simp only at hnw; omega)
  refine ⟨by unfold NoWrap; rw [e]; simp only at hnw; omega, e, fun i hi ↦ ⟨_, hmem, ?_⟩⟩
  rw [addr2]
  exact inRange_of (show NoWrap (g 34) (48 * (g 33).toNat) from hnw) (by omega)

/-- **`dR`'s walk**: `decode_op`'s error to `errOps`; room for the `Op` (`grow_one` dead), its
bytes copied, to `x80`. -/
theorem stepDR (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {j : Nat}
    {ps : List Op}
    (kE : ∀ g s, AtS c errOps (PErrOps c) g s → Eventually (step1 Host.exe) Q s)
    (kX : ∀ g s, AtS c x80 (PX80 c j ps) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c dR (PDR c j ps) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : dR.rs.take 6 = baseRs := rfl
  obtain ⟨⟨hj, hJ, h123, h124⟩, hj', hst⟩ := hA.p
  obtain ⟨hmp, hlen, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have henv : (dR.envAt c.k g s.data).vars = g := rfl
  have hb0 : (dR.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (dR.envAt c.k g s.data) (dR.S.withKnownBytes 0 (slot 152) 8 (.var 34)) s.data :=
    hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1
  have hres := res_bytes (A := dR) rfl hA (by decide +kernel)
  obtain ⟨htag, hu32⟩ := res_fields (d := s.data.dmem) (a := c.base + BitVec.ofNat 64 24)
    (x := g 125) fun i hi ↦ by
      have := hres i (by omega)
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero] at this
      rw [Repr.addr_add]
      exact this
  have hlt := instrs_lt h
  have h35 : g 35 = BitVec.ofNat 64 j := by
    rw [← hlen]
    apply BitVec.eq_of_toNat_eq
    rw [hov.1, toNat_ofNat_lt (by omega)]
  refine walk_then hp wDR hA.wf ⟨trivial, trivial, rfl, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `decode_op`'s error: to `errOps`.
    have hff : (g 125).toNat % 256 = 255 := by
      have e : (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 125)))
          (.lit 18446744073709551615)).eval (dR.envAt c.k g s.data) = true := hc.1
      rw [cmp_ff, decide_eq_true_iff] at e
      exact e
    obtain ⟨s', hd, hs'⟩ : ∃ s', decodeOp c.A.instructions[j] = .error s' ∧
        DecodeOp.u32At s.data.dmem (c.base + BitVec.ofNat 64 24) 4 = s' := by
      revert hst
      cases decodeOp c.A.instructions[j] with
      | ok op => intro hst; have := opAt_tag hst; omega
      | error s' => intro hst; exact ⟨s', rfl, hst.2⟩
    have hs32 : s' < 2 ^ 32 := by
      rw [← hs']
      exact ProverX64V3Clmul.Shim.Drop.Hints.wordOf_lt _ _ 4
    have h29 : (gOf σDE (dR.envAt c.k g s.data) 29).toNat = s' := by
      show (Sym.bytesOf (g 125) 4 4).toNat = s'
      rw [Sym.bytesOf, BitVec.toNat_ofNat, ← hs', hu32]
      have : (g 125).toNat / 2 ^ 32 < 2 ^ 32 :=
        Nat.div_lt_of_lt_mul (by have := (g 125).isLt; simpa using this)
      simp only [show 8 * 4 = 32 from rfl]
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    exact kE _ s1 (edge_step h hrs hA hb hm hpc (B := errOps) (σs := σDE) (p := 6)
      (lim := dirty0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hb1 _ ↦ ⟨[true, true], s',
        ⟨leads_ops_err h hj hmp hd, fun he ↦ absurd he (quiet_op _ _ hd)⟩, h29, hs32, hb1⟩)
  · -- The `Op`: to `x80`.
    have hne : (g 125).toNat % 256 ≠ 255 := by
      have e : (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 125)))
          (.lit 18446744073709551615)).eval (dR.envAt c.k g s.data) = false := hc.2.1
      rw [cmp_ff, decide_eq_false_iff_not] at e
      exact e
    obtain ⟨op, hd, hop⟩ : ∃ op, decodeOp c.A.instructions[j] = .ok op ∧
        DecodeOp.OpAt s.data.dmem (c.base + BitVec.ofNat 64 24) op := by
      revert hst
      cases decodeOp c.A.instructions[j] with
      | ok op => intro hst; exact ⟨op, rfl, hst⟩
      | error s' => intro hst; exact absurd (htag.symm.trans hst.1) hne
    have hw : writesWithin wDR.S1 dirty0 = true := by decide +kernel
    obtain ⟨hb1, -, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
    have hjc : j < (g 33).toNat := by rw [h33]; exact hj
    obtain ⟨hnwS, -, hinS⟩ := oslot_facts hb1 hjc
    have h131 : gOf σDX (dR.envAt c.k g s.data) 131 = g 34 + BitVec.ofNat 64 (48 * j) := by
      show BinOp.apply .add .W64 (g 34) (off48.eval (dR.envAt c.k g s.data)) = _
      rw [off48_eval _ (by omega) h35]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hgk : ∀ k, k ≠ 131 → gOf σDX (dR.envAt c.k g s.data) k = g k := fun k hk ↦ by
      rw [gOfN (lookupNone (by simp [σDX]; omega))]; rfl
    refine kX _ s1 (edge_step h hrs hA hb hm hpc (B := x80) (σs := σDX) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_todo h rfl rfl hA rfl rfl (by decide) (fun k hk ↦ hgk k (by omega)) hb1
        (b := gOf σDX (dR.envAt c.k g s.data) 131) (n := 48) rfl (by decide)
        (by rw [h131]; exact hnwS) (by rw [h131]; exact hinS)) (fun q hq ↦ ?_)
      (fun q hq ↦ by cases hq) fun hb1' _ ↦ ?_)
    · simp only [x80, mk, List.mem_singleton] at hq
      subst hq
      show _ = (x80.envAt c.k (gOf σDX (dR.envAt c.k g s.data)) s1.data).base 6 +
        BitVec.ofInt 64 0
      rw [Env.base_eq (n := 48) (b := gOf σDX (dR.envAt c.k g s.data) 131) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hfw : ∀ o, o < 48 → findWrite 0 (slot 16 + o) wDR.S1.mem = none := by decide +kernel
    have hfp : ∀ o, o < 16 → findWrite 0 (slot 152 + o) wDR.S1.mem = none := by decide +kernel
    have hagO : AgreeAt s.data.dmem s1.data.dmem (c.base + BitVec.ofNat 64 24) 48 := fun i hi ↦ by
      rw [Repr.addr_add, show 24 + i = slot 16 + i by simp only [slot]]
      exact leaf_frame (A := dR) rfl hA hm (by simp only [slot, fsz]; omega) (hfw i hi)
    have hblk : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
        s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
      fun b hbm i hi ↦ todo_same h hrs hA hb (by decide +kernel) hsame hbm hi
    have hN1 : NamesVec c s1.data.dmem g c.A.names := by
      refine hN.frame (fun i hi ↦ ?_) fun p hp hm0 ↦ by rw [hb1.2.2.1 p hp hm0, hb.2.2.1 p hp hm0]
      have hn0 : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
      have := hblk (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat)
        (by simp [nameOpBlocks, vecBlock, hn0]) i (by simp only; rw [hN.2.1]; omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have hov1 : OpsVec s1.data.dmem g ps := hov.frame fun h0 i hi ↦
      hblk (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat)
        (by simp [nameOpBlocks, vecBlock, h0]) i hi
    have hpl1 : OpsPL c s1.data.dmem g := fun i hi ↦ by
      refine ⟨?_, ?_⟩
      · rw [leaf_frame (A := dR) rfl hA hm (by simp only [slot, fsz]; omega) (hfp i (by omega))]
        exact (hpl i hi).1
      · rw [show slot 160 + i = slot 152 + (8 + i) by simp only [slot]; omega,
          leaf_frame (A := dR) rfl hA hm (by simp only [slot, fsz]; omega) (hfp _ (by omega)),
          show slot 152 + (8 + i) = slot 160 + i by simp only [slot]; omega]
        exact (hpl i hi).2
    have hgk' : ∀ k, k < 125 → gOf σDX (dR.envAt c.k g s.data) k = g k := fun k hk ↦
      hgk k (by omega)
    exact ⟨⟨hj, OpsJ.congr ⟨hmp, hlen, hb1, hN1, hg, h33, hcap, hov1, hpl1⟩ fun k hk ↦ hgk' k (by omega),
      by rw [hgk' 123 (by decide)]; exact h123, by rw [hgk' 124 (by decide)]; exact h124⟩, hj, op,
      hd, OpAt.frame hagO hop⟩
  · -- `grow_one`: no room, dead.
    exfalso
    have he := condEq hc.1
    rw [show (Sym.var 35).eval (dR.envAt c.k g s.data) = g 35 from rfl,
      show (Sym.var 33).eval (dR.envAt c.k g s.data) = g 33 from rfl, h35] at he
    have := congrArg BitVec.toNat he
    rw [toNat_ofNat_lt (by omega), h33] at this
    omega


/-! ## From `x80`: the `Op` stored -/

/-- `96 k` less `96`, as `.LBB19_80` computes the records' bytes left. -/
theorem addNeg96 {k : Nat} (hk : 1 ≤ k) (hk' : 96 * k < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551520) (BitVec.ofNat 64 (96 * k)) =
      BitVec.ofNat 64 (96 * (k - 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h8 : (18446744073709551520 : Nat) = 2 ^ 64 - 96 := by norm_num
  rw [h8]
  generalize hN : (2 : Nat) ^ 64 = N at hk' ⊢
  rw [show N - 96 + 96 * k = N + 96 * (k - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- `96` more than `x`. -/
theorem add96 (x : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x + 96) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, Nat.add_comm]

/-- **The instructions' loop's facts past record `j`**, `op` stored at slot `j` by a leaf of
`x80`'s walk, the length `j + 1` (ghost `35`). -/
theorem x80_ops (h : SHyp c) {j : Nat} {ps : List Op} {op : Op} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c x80 (PX80 c j ps) g s) (hj : j < c.A.instructions.length)
    (hd : decodeOp c.A.instructions[j] = .ok op)
    (hop : DecodeOp.OpAt s.data.dmem (c.base + BitVec.ofNat 64 24) op) {s1 : MachineState}
    (hm : Match (x80.envAt c.k g s.data) wX80.S0 s1.data)
    (hsame : ∀ a, ¬ InLim (x80.envAt c.k g s.data) (dirty0 ++ [(6, 0, 48)]) a →
      s1.data.dmem.get? a = s.data.dmem.get? a)
    (hb1 : SBase c (nameOpBlocks g) s1.data) {g' : Nat → BitVec 64}
    (he : ∀ k, k < 120 → k ≠ 35 → g' k = g k) (h35' : g' 35 = BitVec.ofNat 64 (j + 1)) :
    OpsJ c s1.data g' (j + 1) (ps ++ [op]) := by
  obtain ⟨⟨-, hJ, -, -⟩, -⟩ := hA.p
  obtain ⟨hmp, hlen, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hlt := instrs_lt h
  have h35 : g 35 = BitVec.ofNat 64 j := by
    rw [← hlen]
    apply BitVec.eq_of_toNat_eq
    rw [hov.1, toNat_ofNat_lt (by omega)]
  have hjc : j < (g 33).toNat := by rw [h33]; exact hj
  obtain ⟨hnwS, hxS, hinS⟩ := oslot_facts hb hjc
  have hb0 : (x80.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have e6 : (x80.envAt c.k g s.data).regions[6]? = some (g 131, 48) := rfl
  have h131 : g 131 = g 34 + BitVec.ofNat 64 (48 * j) := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 34) off48) 6 0 (by decide)
    rw [Env.base_eq e6, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 34) (off48.eval (x80.envAt c.k g s.data)) = _
    rw [off48_eval _ (by omega) h35]
    simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨-, ⟨σ, hn, ht, -⟩, hR0, -⟩ := hb
  -- The leaf's region-6 writes are slot `j`'s bytes.
  have hlim6 : ∀ a, InLim (x80.envAt c.k g s.data) [(6, 0, 48)] a →
      ∃ t < 48, a = g 34 + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 t := fun a ha ↦ by
    have hr := inLim_single e6 (by rw [h131]; exact hnwS) ha
    rw [h131] at hr
    obtain ⟨t, ht', he'⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwS hr
    exact ⟨t, ht', he'⟩
  have hn0 : (g 33).toNat ≠ 0 := by omega
  have hmemO : (g 34, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
    have : (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
      simp [nameOpBlocks, vecBlock, hn0]
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hnwO : (g 34).toNat + 48 * (g 33).toNat ≤ 2 ^ 64 := (hn.2.1.2.2 _ (ht.2 _ hmemO).1).2.1
  -- A byte of a block `start` owns, apart from slot `j`, is as at `x80`.
  have hkeep : ∀ b ∈ nameOpBlocks g, ∀ i < b.2,
      (∀ t < 48, b.1 + BitVec.ofNat 64 i ≠ g 34 + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 t) →
      s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hbm i hi hne ↦ hsame _ fun hl ↦ by
      rcases inLim_append.mp hl with hl | hl
      · exact (writable_lim h h.got rfl hA.fixed (by decide +kernel) hl).1.not_fresh
          ((ht.2 b hbm).2.1 i hi)
      · obtain ⟨t, ht', he'⟩ := hlim6 _ hl
        exact hne t ht' he'
  have hnb : nameOpBlocks g' = nameOpBlocks g := by
    unfold nameOpBlocks
    rw [he 30 (by omega) (by omega), he 31 (by omega) (by omega), he 33 (by omega) (by omega),
      he 34 (by omega) (by omega)]
  -- The names' buffer, apart from the instructions'.
  have hN1 : NamesVec c s1.data.dmem g c.A.names := by
    refine hN.frame (fun i hi ↦ ?_) fun p hp hm0 ↦ by rw [hb1.2.2.1 p hp hm0, hR0 p hp hm0]
    have hn0' : (g 30).toNat ≠ 0 := by rw [hN.2.1]; omega
    have hmemN : (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat) ∈ nameOpBlocks g := by
      simp [nameOpBlocks, vecBlock, hn0']
    have hne : (BitVec.ofNat 64 (g 31).toNat, 16 * (g 30).toNat) ≠ (g 34, 48 * (g 33).toNat) := by
      intro e
      have hnd := ht.1
      simp only [nameOpBlocks, vecBlock, hn0', hn0, ite_false, List.singleton_append] at hnd
      rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hnd
      exact (List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr (by rw [← e]))
    have := hkeep _ hmemN i (by simp only; rw [hN.2.1]; omega) fun t ht' ↦ by
      rw [addr2]
      exact live_apart hn.2.1 (ht.2 _ hmemN).1 (ht.2 _ hmemO).1 hne (by simp only; rw [hN.2.1]; omega)
        (show 48 * j + t < 48 * (g 33).toNat by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  -- The `Op`'s bytes at slot `j`.
  have hcp : copiedB wX80.S0 6 0 48 125 = true := by decide +kernel
  have hres := res_bytes (A := x80) rfl hA (by decide +kernel)
  have hslot : ∀ i < 48, s1.data.dmem.get? (g 34 + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 i) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := copiedB_spec hm e6 (by decide) hcp hi
    rw [Nat.zero_add] at this
    rw [← h131, this, Repr.addr_add, hres i hi]
    rfl
  have hop1 : DecodeOp.OpAt s1.data.dmem (elemAddr (g 34).toNat 48 j) op := by
    unfold elemAddr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact OpAt.move hslot hop
  -- The `Vec`'s other elements.
  have helem : ∀ k, k < j → AgreeAt s.data.dmem s1.data.dmem (elemAddr (g 34).toNat 48 k) 48 :=
    fun k hk t htt ↦ by
      have := hkeep _ hmemO (48 * k + t) (by simp only; omega) fun t' ht' e ↦ by
        have e1 : (g 34 + BitVec.ofNat 64 (48 * k + t)).toNat = (g 34).toNat + (48 * k + t) :=
          toNat_add_ofNat _ _ (by omega)
        have e2 : (g 34 + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 t').toNat =
            (g 34).toNat + (48 * j + t') := by
          rw [addr2]; exact toNat_add_ofNat _ _ (by omega)
        have := congrArg BitVec.toNat e
        simp only at this
        rw [e1, e2] at this
        omega
      unfold elemAddr
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Repr.addr_add]
      exact this
  obtain ⟨hlen', hcap63, hp0, hal8, hel⟩ := hov.2.1
  refine ⟨mapM_take_succ hj hmp hd, by simp [hlen], by rw [hnb]; exact hb1,
    hN1.congr fun k h1 h2 ↦ he k (by omega) (by omega),
    hg.congr fun k h1 h2 ↦ he k (by omega) (by omega), by rw [he 33 (by omega) (by omega)]; exact h33,
    hcap, ⟨?_, ?_, ?_⟩, fun i hi ↦ ⟨?_, ?_⟩⟩
  · rw [h35', toNat_ofNat_lt (by omega)]
    simp [hlen]
  · rw [he 33 (by omega) (by omega), he 34 (by omega) (by omega)]
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, hcap63, hp0, hal8,
      fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkj : k < j
    · rw [List.getElem_append_left (by omega)]
      obtain ⟨hmk, hok⟩ := hel k (by omega)
      exact ⟨(helem k hkj).mapped hmk, OpAt.frame (helem k hkj) hok⟩
    · have hk' : k = j := by omega
      subst hk'
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_singleton]
      refine ⟨fun i hi ↦ ?_, hop1⟩
      unfold elemAddr
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hslot i hi, Repr.addr_add, hres i hi]
      rfl
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [he 34 (by omega) (by omega)]
    have hfw152 : ∀ t < 8, findWrite 0 (slot 152 + t) wX80.S0.mem = none := by decide +kernel
    rw [leaf_frame (A := x80) rfl hA hm (by simp only [slot, fsz]; omega) (hfw152 i hi)]
    exact (hpl i hi).1
  · rw [h35']
    rw [hm.mem 0 c.base (fsz + 8) (base0 rfl hA.fixed s.data _) _ (by simp only [slot, fsz]; omega)]
    have hw160 : ∀ t < 8, findWrite 0 (slot 160 + t) wX80.S0.mem =
        some (.bin .add .W64 (.var 35) (.lit 1), t) := by decide +kernel
    unfold memByte
    rw [hw160 i hi]
    show some (byteOf (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1)) i) = _
    rw [h35]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]

/-- **`x80`'s walk**: the `Op` stored at slot `j`, `j + 1`; past the last record to `c63`, else to
`l59`. -/
theorem stepX80 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {j : Nat}
    {ps : List Op}
    (kC : ∀ g s, AtS c c63 (PC63 c) g s → Eventually (step1 Host.exe) Q s)
    (kL : ∀ ps' g s, AtS c l59 (PL59 c (j + 1) ps') g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c x80 (PX80 c j ps) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : x80.rs.take 6 = baseRs := rfl
  obtain ⟨⟨hj, hJ, h123, h124⟩, _hj2, op, hd, hop⟩ := hA.p
  obtain ⟨hmp, hlen, hb, hN, hg, h33, hcap, hov, hpl⟩ := hJ
  have hlt := instrs_lt h
  have h35 : g 35 = BitVec.ofNat 64 j := by
    rw [← hlen]
    apply BitVec.eq_of_toNat_eq
    rw [hov.1, toNat_ofNat_lt (by omega)]
  have hjc : j < (g 33).toNat := by rw [h33]; exact hj
  obtain ⟨hnwS, -, hinS⟩ := oslot_facts hb hjc
  have hb0 : (x80.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hm0 : Match (x80.envAt c.k g s.data) (x80.S.withKnownBytes 0 (slot 152) 8 (.var 34)) s.data :=
    hA.m.withKnownBytes fun i hi ↦ by rw [hb0]; exact (hpl i hi).1
  have e6 : (x80.envAt c.k g s.data).regions[6]? = some (g 131, 48) := rfl
  have h131 : g 131 = g 34 + BitVec.ofNat 64 (48 * j) := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 34) off48) 6 0 (by decide)
    rw [Env.base_eq e6, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 34) (off48.eval (x80.envAt c.k g s.data)) = _
    rw [off48_eval _ (by omega) h35]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hlimH : ∀ a, InLim (x80.envAt c.k g s.data) [(6, 0, 48)] a → InTodo (nameOpBlocks g) a :=
    fun a ha ↦ by
      have hr := inLim_single e6 (by rw [h131]; exact hnwS) ha
      rw [h131] at hr
      obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwS hr
      exact hinS t ht'
  have h96 : 96 * (c.A.instructions.length - j) < 2 ^ 64 := by
    have : 96 * (c.A.instructions.length - j) < 2 ^ 39 := by omega
    exact Nat.lt_trans this (by norm_num)
  have hleft : (Sym.bin .add .W64 (.lit 18446744073709551520) (.var 124)).eval
      (x80.envAt c.k g s.data) = BitVec.ofNat 64 (96 * (c.A.instructions.length - (j + 1))) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551520) (g 124) = _
    rw [h124, addNeg96 (by omega) h96, Nat.sub_sub]
  have hlast : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551520)
      (.var 124)) (.lit 0)).eval (x80.envAt c.k g s.data) = b →
      (j + 1 = c.A.instructions.length ↔ b = true) := fun {b} hc ↦ by
    rw [ev_eqlit0, hleft] at hc
    have h35' : 96 * (c.A.instructions.length - (j + 1)) < 2 ^ 64 := by omega
    rw [← hc, decide_eq_true_iff, ofNat_eq0_iff h35']
    omega
  have hj1 : BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
    rw [h35]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  refine walk_then hp wX80 hA.wf ⟨trivial, trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Past the last record: to `c63`.
    have hjn : j + 1 = c.A.instructions.length := (hlast hc.1).mpr rfl
    refine kC _ s1 (edge_heap h rfl hA hb hm hpc (B := c63) (σs := σXC) (p := 6) (limF := dirty0)
      (limH := [(6, 0, 48)]) (by decide +kernel) (by decide +kernel) hlimH (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hb1 hsame ↦ ⟨ps ++ [op], ?_, ?_⟩)
    · rw [← List.take_of_length_le (show c.A.instructions.length ≤ j + 1 by omega)]
      exact mapM_take_succ hj hmp hd
    · rw [← hjn]
      exact x80_ops h hA hj hd hop hm hsame hb1 (fun k _ hk ↦ by
        rw [gOfN (lookupNone (by simp [σXC]; omega))]; rfl) hj1
  · -- On to record `j + 1`.
    have hj1' : j + 1 < c.A.instructions.length := by
      have := (hlast hc.1).not.mpr (by decide)
      omega
    refine kL (ps ++ [op]) _ s1 (edge_heap h rfl hA hb hm hpc (B := l59) (σs := σXL) (p := 6)
      (limF := dirty0) (limH := [(6, 0, 48)]) (by decide +kernel) (by decide +kernel) hlimH
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hb1 hsame ↦ ⟨hj1', x80_ops h hA hj hd hop hm hsame hb1 (fun k h1 hk ↦ by
        rw [gOfN (lookupNone fun q hq ↦ by
          simp only [σXL, σXC, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false] at hq
          rcases hq with rfl | rfl | rfl <;> (dsimp only; omega))]
        rfl) hj1, ?_, ?_⟩)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 123) = _
      have := (instr_byte h hj1' (t := 0) (by decide)).2.2
      rw [h123, add96]
      congr 1
    · exact hleft


end

section checks
example : callOk2 [] [] vrM c56 vR 6 wC56.S0 dirty0 [(0, 24, 48)] [] = true := by heavy_decide
example : (c56.dirty ++ dirty0 ++ [(0, 24, 48)]).all (covered [] (exOf [] vrM) c56 vR) = true := by
  heavy_decide
example : edgeOk2 σVE vR errNames 6 wVR.S0 dirty0 = true := by heavy_decide
example : edgeOk2 σVC vR c63 6 wVR.S1 dirty0 = true := by heavy_decide
example : edgeOk2 σVL vR l59 6 wVR.S2 dirty0 = true := by heavy_decide
example : callOk2 [] [] drM l59 dR 6 wL59.S0 dirty0 [(0, 24, 72)] [] = true := by heavy_decide
example : edgeOk2 σDE dR errOps 6 wDR.S0 dirty0 = true := by heavy_decide
example : edgeOk2 σDX dR x80 6 wDR.S1 dirty0 = true := by heavy_decide
example : edgeOk2 σXC x80 c63 6 wX80.S0 (dirty0 ++ [(6, 0, 48)]) = true := by heavy_decide
example : edgeOk2 σXL x80 l59 6 wX80.S0 (dirty0 ++ [(6, 0, 48)]) = true := by heavy_decide
end checks


end

end ProverX64V3Clmul.Shim.StartK
