module

public import ProverX64V3Clmul.Trace.Append.Link

/-!
# `RowSet::append`: from a table's join to the next table's dispatch (x86-64)

- `link_next`: from a table's join's end (`BJoin`), `between_spec` reaches the next table's dispatch,
  where its hypotheses hold with the canonical ghosts (`DEntry`, `AGhost.dg`) and the link carries
  on (`Link`).
- `link_tail`: at the `KECCAK` table's join's end, the epilogue's hypotheses.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-! ## The frame as numbers -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {F sf : BitVec 64} {Q : Parts}
  {start : Nat} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {m : MachineData}

/-- The frame through the return address, as numbers. -/
theorem ProHyp.nums (h : ProHyp rt S σ F sf Q start K Z B m) :
    (F - 8#64).toNat = F.toNat - 8 ∧ F.toNat + 224 ≤ 2 ^ 64 ∧ S + 8 ≤ F.toNat ∧
      (rspOf m).toNat = F.toNat + 216 := by
  have hfn := h.frameNw
  have hlo := h.frameLo
  have eF : (F - 8#64).toNat = F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  refine ⟨eF, by omega, hlo, ?_⟩
  show (reg m .rsp).toNat = _
  rw [h.rsp, slot, toNat_add_ofNat _ _ (by omega)]

/-- The entry's stack, from `S + 8` bytes below the frame through the return address, is data
memory. -/
theorem ProHyp.mapped (h : ProHyp rt S σ F sf Q start K Z B m) {q : BitVec 64}
    (h1 : F.toNat - (S + 8) ≤ q.toNat) (h2 : q.toNat < F.toNat + 224) : (m.dmem.get? q).isSome := by
  obtain ⟨-, hF, hlo, hrsp⟩ := h.nums
  obtain ⟨⟨-, -, hmap⟩, -⟩ := h.pre
  have hq : scratchRet m (S + 224) q := by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
    omega
  unfold scratchRet InRange at hq
  have := hmap _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

end

theorem upper_nums {F q : BitVec 64} (hF : F.toNat + 224 ≤ 2 ^ 64) (hq : upper F q) :
    F.toNat + 168 ≤ q.toNat ∧ q.toNat < F.toNat + 224 := by
  have e : (slot F 168).toNat = F.toNat + 168 := by rw [slot, toNat_add_ofNat _ _ (by omega)]
  have := toNat_of_inRange (by rw [e]; omega) hq
  omega

theorem low_nums {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : low F S q) :
    F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < F.toNat + 176 := by
  have e := hF.lowBase
  have := hF.hi
  have := hF.lo
  have := toNat_of_inRange (by rw [e]; omega) hq
  omega

/-! ## What the precondition gives -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte one table keeps is kept by every earlier table's dispatch. -/
theorem AGhost.kd_of {A : AGhost} {tb t : Tbl} (h : tb.idx ≤ t.idx) {q : BitVec 64} (hq : (A.g t).K q) :
    A.Kd tb q :=
  ⟨t, h, hq⟩

namespace AppendPre

variable (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- What the resize keeps, the dispatch keeps. -/
theorem kd_of_krd {tb : Tbl} {q : BitVec 64} (hq : A.Krd tb q) : A.Kd tb q :=
  (hpre.thyp tb).zKeep q ((hpre.rtab tb).zKr q hq)

/-- A kept byte is off the frame through the return address and not the runtime's at the entry. -/
theorem k_off {tb : Tbl} {q : BitVec 64} (hq : A.Kd tb q) :
    ¬ InRange (A.F - 8#64) 232 q ∧ ¬ A.σ0.own q := by
  obtain ⟨t, -, ht⟩ := hq
  exact hpre.pro.keep q ⟨t, Nat.zero_le _, ht⟩

/-- `IN_TASK` is a byte every dispatch keeps. -/
theorem it_kd (tb : Tbl) : A.Kd tb A.it :=
  hpre.kd_of_krd ((hpre.pub tb).pubK A.it (.inr (.inl (by simp [InRange]))))

/-- `IN_TASK` is off the frame through the return address. -/
theorem it_off {q : BitVec 64} (hq : InRange A.it 1 q) : ¬ InRange (A.F - 8#64) 232 q :=
  (hpre.k_off (tb := .xor) (by rw [eq_of_inRange_one hq]; exact hpre.it_kd .xor)).1

/-- The saved registers' words are off `IN_TASK`. -/
theorem upper_not_it {q : BitVec 64} (hq : upper A.F q) : ¬ InRange A.it 1 q := fun hit ↦ by
  obtain ⟨eF, hF, -, -⟩ := hpre.pro.nums
  have := upper_nums hF hq
  exact hpre.it_off hit ((Runtime.inRange_iff (by omega)).mpr (by omega))

end AppendPre

end

/-! ## The `KECCAK` join's end to the epilogue -/

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **At the `KECCAK` join's end, the epilogue's hypotheses**: `BHyp`, the entry's saved words in
the frame at bytes the step keeps, the frame through the return address not wrapping, RSP at the
entry the return address's slot. -/
theorem link_tail (hpre : AppendPre rt S Sw Sd A m0) {st : MachineState} (h : BJoin .kec K0 rt S A m0 st) :
    ∃ σ X, X.H = 160 ∧ BHyp rt S σ X st.data ∧ PSaved X.F m0 st.data.dmem ∧
      (∀ q, upper X.F q → BKeep σ X S st.data q ∧ ¬ X.W q) ∧ X.F.toNat + 224 ≤ 2 ^ 64 ∧
      rspOf m0 = slot X.F 216 := by
  obtain ⟨-, σ, X, hH, hXF, -, -, hb, hl, hW, -, -⟩ := h
  obtain ⟨-, hF, hlo, -⟩ := hpre.pro.nums
  refine ⟨σ, X, hH, hb, hXF ▸ hl.saved, fun q hq ↦ ?_, hXF ▸ hF, hXF ▸ hpre.pro.rsp⟩
  rw [hXF] at hq
  have hn := upper_nums hF hq
  have hrsp : (rspOf st.data).toNat = A.F.toNat := by rw [show rspOf st.data = reg st.data .rsp from rfl, hb.rsp, hXF]
  have hnW : ¬ X.W q := fun hw ↦
    (hW q (.inl ⟨hw, hpre.upper_not_it hq⟩)).1 hq
  refine ⟨⟨(hl.frame q (.inr hq)).1, fun hf ↦ (hW q (.inr hf)).1 hq, fun hs ↦ ?_,
    hl.kept q (hpre.pro.mapped (by omega) hn.2)⟩, hnW⟩
  rw [KeccakGkr.scratch_iff (by omega)] at hs
  omega

end

/-! ## From a table's join to the next table's dispatch -/

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **From a table's join's end to the next table's dispatch**: `between_spec`, then the next
table's hypotheses with the canonical ghosts, the link before it. -/
theorem link_next (hcode : Placed code K0) (hfree : FreeSpec rt S) (hpre : AppendPre rt S Sw Sd A m0)
    {tb : Tbl} (hk : tb ≠ .kec) {st : MachineState} (h : BJoin tb K0 rt S A m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ, Link rt S tb.next.idx A m0 σ st'.data.dmem ∧
      DEntry tb.next K0 rt S Sw Sd (A.dg tb.next st'.data) st') st := by
  sorry

end

end

end ProverX64V3Clmul.Trace.Append
