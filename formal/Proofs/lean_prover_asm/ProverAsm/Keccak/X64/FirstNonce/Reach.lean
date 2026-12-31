module

public import ProverAsm.Keccak.X64.FirstNonce
import ProverAsm.Heavy

/-!
# `first_nonce` from its entry to the rounds' end

C2.02 starts at the cut `post`, after the 23 rounds of the first batch, with the facts `fact m0 23`. Here the machine
reaches that cut from `first_nonce`'s entry, by the walks that `firstNonce_correct` chains:

- `frame_step_batch`: `frame_step` on a range that is not empty, which goes to the first batch and does not return;
- `round_next`: from the cut of round `j < 23` of the batch to that of round `j + 1` (`batch_step`, `head_step`, `mid_step`,
  `mid10_step`);
- **`post_of_entry`**: from the entry, with `FirstNoncePre` and a range that is not empty, to `post` with `fact m0 23`.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement
open ProverAsm.Statement.Keccak ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesFirstNonce

public section

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- **From the prologue's end, on a range that is not empty**: the first batch, from the range's start. -/
theorem frame_step_batch {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hpre : FirstNoncePre m0) (hlt : startOf m0 < stopOf m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 Out0 H0 frameC (FrameF m0) g st) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 24 Out0 H0 (batch (posOf m0)) (fact m0 0) g' st') st := by
  obtain ⟨hF, hdf, h23, hal⟩ := hA.p
  have hst := hpre.2.1
  have hpos : posOf m0 < 25 := hpre.2.2.2.2
  have hs : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hcmp : (SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data) =
      decide (startOf m0 < stopOf m0) := by
    have h3' : (frameC.envAt k g st.data).vars 3 = reg m0 .rdx := h3
    have hs' : (frameC.envAt k g st.data).vars 2 = reg m0 .rcx := hs
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, h3', hs']
    simp [BitVec.ult, UInt64.lt_iff_toNat_lt, startOf, stopOf]
  refine At2.walkR hlift hp hA (main_in rfl rfl rfl hst hA h23) wF (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  -- The empty range: not this one.
  · have hge : ¬startOf m0 < stopOf m0 := by
      have h : (!(SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data)) = true :=
        hc.1
      rw [hcmp] at h
      simpa using h
    exact absurd hlt hge
  -- `at > 24`: not under `FirstNoncePre`.
  · exfalso
    have h : ((SBool.cmp .ult .W64 (.var 4) (.lit 24)).not.and
        (SBool.cmp .eq .W64 (.var 4) (.lit 24)).not).eval (frameC.envAt k g st.data) = true := hc.1
    have h4' : (frameC.envAt k g st.data).vars 4 = reg m0 .rsi := h4
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, h4'] at h
    simp [BitVec.ult] at h
    have h24 : (reg m0 .rsi).toNat = 24 := by have := h.1; unfold posOf at hpos; omega
    exact h.2 (BitVec.eq_of_toNat_eq (by simpa using h24))
  -- The first batch.
  · have hlt : startOf m0 < stopOf m0 := by
      have h : (!(SBool.cmp .ult .W64 (.var 3) (.var 2)).eval (frameC.envAt k g st.data)) = false :=
        hc.2.1
      rw [hcmp] at h
      simpa using h
    replace hm : Match (frameC.envAt k g st.data) wF.S2 st'.data := hm
    replace hpc : st'.pc = Host.addrOf (k + (batch (posOf m0)).i) := hpc
    have hok := chkFB (posOf m0) hpos
    have hkeep : ∀ a < 30, gOf (σB wF.S2) (frameC.envAt k g st.data) a = g a :=
      fun a ha => gOf_keep (lookup_σB_lt _ ha)
    have hreg : (frameC.envAt k g st.data).regions[7]? = some (alignedBase m0, 2624) := by
      rw [Cut.envAt, regions_main rfl, ← h23]
      rfl
    have hfirst : gOf (σB wF.S2) (frameC.envAt k g st.data) firstG = reg m0 .rdx := h3
    have hr9 : gOf (σB wF.S2) (frameC.envAt k g st.data) r9G =
        g 23 + BitVec.ofNat 64 (896 + 32 * posOf m0) := by
      rw [gOf, sv, show (σB wF.S2).lookup r9G = some ((wF.S2.reg .r9).getD (.lit 0)) from rfl,
        Option.getD_some, chkFr9, Option.getD_some]
      have hb7 : (frameC.envAt k g st.data).base 7 = g 23 := by
        rw [Env.base_eq hreg, h23]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb7]
      rw [show (frameC.envAt k g st.data).vars 4 = reg m0 .rsi from h4]
      have hp : (reg m0 .rsi).toNat = posOf m0 := rfl
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, shiftCount]
      have hsh : (BitVec.toNat (low Width.W8 5#64) &&& shiftMask Width.W64) = 5 := by decide
      have hM : Width.W64.bits = 64 := rfl
      have h0 : (BitVec.ofInt 64 0).toNat = 0 := rfl
      have hlt := (g 23).isLt
      rw [hsh, h0, Nat.shiftLeft_eq, hp, show (2 : Nat) ^ 5 = 32 from rfl]
      simp only [hM]
      omega
    have hbase : Base m0 (gOf (σB wF.S2) (frameC.envAt k g st.data)) st'.data := by
      refine ⟨stackFrame_step hF (hm.sameOutside_within hA.wf (writes_of_edge hok)) hreg hst,
        hm.df.trans hdf, by rw [hkeep 23 (by decide)]; exact h23, fun r hr => ?_, fun i hi => ?_,
        ?_, ?_, ?_, hpos⟩
      · rw [hkeep r (by simp at hr; omega)]
        exact hal r hr
      · rw [gOf, sv, lookup_σB_tG _ hi, Option.getD_some]
        show (frameC.envAt k g st.data).load 1 (8 * i) 8 = _
        rw [NativeRustcX64.KeccakF.load_lane hi]
        have hb1 : (frameC.envAt k g st.data).base 1 = reg m0 .rdi := by
          rw [Env.base, Cut.envAt, regions_main rfl, ← h5]
          rfl
        rw [hb1, show (frameC.envAt k g st.data).mem0 = st.data.dmem from rfl, tpl_bytes hpre hF,
          lane_eq _ _ hi]
        rfl
      · show UInt64.ofBitVec _ < _
        rw [hfirst]
        exact hlt
      · show res m0 (startOf m0) = res m0 (UInt64.ofBitVec _)
        rw [hfirst]
        rfl
      · rw [hr9, hkeep 23 (by decide)]
    refine .done _ ⟨_, mainEdge (S := wF.S2) hA hm hpc hok rfl (fun q hq => ?_) rfl rfl rfl
      (fun r hr => lookup_σB_lt _ (by simp at hr; omega)) (fun q hq => ?_)
      ⟨hbase, fun h => by omega, fun h => by omega⟩ hal⟩
    · simp only [frameC, List.mem_singleton] at hq
      simp [hq, dirtyM]
    · simp only [batch, mkCut, List.mem_singleton] at hq
      subst hq
      have hr : ((batch (posOf m0)).envAt k (gOf (σB wF.S2) (frameC.envAt k g st.data))
          st'.data).regions[7]? = some (gOf (σB wF.S2) (frameC.envAt k g st.data) 23, 2624) := by
        rw [Cut.envAt, regions_main rfl]
        rfl
      dsimp only
      rw [Env.base_eq hr]
      show gOf (σB wF.S2) (frameC.envAt k g st.data) r9G = _
      rw [hbase.r9, show (896 + 32 * (posOf m0 : Int)) = ((896 + 32 * posOf m0 : Nat) : Int) by omega,
        BitVec.ofInt_natCast]


/-- **From the cut of round `j` of a batch to that of round `j + 1`**, for `j < 23`. -/
theorem round_next {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack) {j : Nat} (hj : j < 23) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 Out0 H0 (node (posOf m0) j) (fact m0 j) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (node (posOf m0) (j + 1)) (fact m0 (j + 1)) g' st') st := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [node_batch] at hA
    refine (batch_step hlift rfl hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
    have e : node (posOf m0) (0 + 1) = head 0 := node_head _ 0 (by omega)
    rw [e]
    exact h
  obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q + 1 ∨ j = 2 * q + 2 := ⟨(j - 1) / 2, by omega⟩
  · rw [node_head _ q (by omega)] at hA
    refine (head_step hlift (by omega) hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by omega, node_mid _ q (by omega)]
    exact h
  · rw [node_mid _ q (by omega)] at hA
    by_cases hq : q < 10
    · refine (mid_step hlift hq hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
      rw [show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by omega, node_head _ (q + 1) (by omega)]
      exact h
    · obtain rfl : q = 10 := by omega
      exact (mid10_step hlift hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', h⟩

/-- From the cut of round `j` of a batch to the rounds' end, `post`, with `fact m0 23`. -/
theorem rounds_to_post {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack) :
    ∀ (n j : Nat), j + n = 23 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 24 Out0 H0 (node (posOf m0) j) (fact m0 j) g st →
      Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 post (fact m0 23) g' st') st
  | 0, j, h, g, _, hA => by
    obtain rfl : j = 23 := by omega
    exact .done _ ⟨g, hA⟩
  | n + 1, j, h, _, _, hA =>
    (round_next hlift hp hst (by omega) hA).bindR fun _ ⟨_, h'⟩ => rounds_to_post hlift hp hst n (j + 1) (by omega) h'

/-- **From `first_nonce`'s entry to the rounds' end**: with `FirstNoncePre` and a range that is not empty, the machine
reaches `post`, after the 23 rounds of the first batch, with `fact m0 23`. -/
theorem post_of_entry {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hpre : FirstNoncePre m0) (hlt : startOf m0 < stopOf m0) :
    Eventually tr (fun st => ∃ g, At2 k m0 24 Out0 H0 post (fact m0 23) g st) ⟨m0, Host.addrOf k⟩ :=
  (entry_step hlift hp hpre).bindR fun _ ⟨_, hA⟩ => (frame_step_batch hlift hp hpre hlt hA).bindR fun _ ⟨_, hB⟩ =>
    rounds_to_post hlift hp hpre.2.1 23 0 rfl (by rw [node_batch]; exact hB)

end

end

end ProverAsm.Keccak.X64.FirstNonce

#guard_axioms ProverAsm.Keccak.X64.FirstNonce.frame_step_batch
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.round_next
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.rounds_to_post
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.post_of_entry
