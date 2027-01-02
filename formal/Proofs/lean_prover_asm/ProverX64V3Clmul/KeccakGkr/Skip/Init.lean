module

public import ProverX64V3Clmul.KeccakGkr.Skip.Alloc
public import ProverX64V3Clmul.KeccakGkr.Skip.Copy12
public import ProverX64V3Clmul.KeccakGkr.Skip.Calls
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# An empty slot's weights: the allocations and the copies (x86-64)

Each of the three weight vectors of `SkipBlock::new` is a `malloc(12800)` and a copy (`CopyGoal`).

- `copy0_goal`: copy `0` (`copy0_run`) as a `CopyGoal`.
- `alloc_copy`: from `malloc`'s entry, the allocation and the copy: the stop of a failed `malloc`, or a new live block
  holding word `c` of the weights' entries, the run's effect a `Frame`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section
variable [Host] {k : Nat}

/-- Copy `0` as a `CopyGoal`. -/
theorem copy0_goal (hp : Placed code k) {Rd Wr : BitVec 64 → Prop} : CopyGoal Rd Wr 0 (k + b9Offset) (k + b17Offset) := by
  intro F W buf st hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR
  refine (copy0_run hp hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR).monoR fun st' h ↦ ?_
  refine h.imp id fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, fun e he ↦ ?_, h7⟩
  simpa only [Nat.mul_zero, Nat.zero_add] using h6 e he

/-- **An allocation and a weight copy**: from `malloc`'s entry, with RDI `12800`, the frame's
return address at RSP `F - 8` returning to copy `c`'s null test at `kT`, and RBX the weights `W`,
whose `38400` bytes are data memory off the runtime's and off the call's scratch stack: the stop of a failed `malloc`, or
a new block `buf`, live, its bytes the runtime's or unmapped at the call and no longer the runtime's
nor on the call's stack, holding word `c` of the `1600` entries; at `kE`, RSP `F`, RAX `buf`, the
callee-saved registers kept; the run's effect a `Frame` that writes the call's scratch stack and
the block. -/
theorem alloc_copy {E : RunCfg} {rt : Runtime} {S S' : Nat} {m0 : MachineData} {In : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) {c kT kE : Nat} (hc : c < 3)
    (hs : LibSite.c "malloc" (Host.addrOf kT) VecExit ∈ skipCalls k) (hcopy : ∀ Rd Wr, CopyGoal Rd Wr c kT kE) {σ : RtState} {F W : BitVec 64} {st : MachineState}
    (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf kT)
    (hrsp : rspOf st.data = F - 8#64) (hrdi : reg st.data .rdi = 12800#64)
    (hrbx : reg st.data .rbx = W) (hpre : RtPre rt S' σ st.data) (hdf : CallRule st.data)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hfrO : ∀ p, InRange (F - 8#64) 33896 p → ¬ σ.own p) (hWN : NoWrap W 38400)
    (hW : ∀ p, InRange W 38400 p →
      ¬ σ.own p ∧ (st.data.dmem.get? p).isSome ∧ ¬ scratch st.data S' p)
    (hOn : E.OnStk S' st.data) (hFr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p) (hWI : ∀ p, InRange W 38400 p → In p) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨ ∃ σ' buf, buf ≠ 0 ∧
      st'.pc = Host.addrOf kE ∧ rspOf st'.data = F ∧ reg st'.data .rax = buf ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ st'.data.df = false ∧
      Frame rt σ σ' (fun p ↦ scratch st.data S' p ∨ InRange buf 12800 p) (fun _ ↦ False)
        st.data st'.data ∧
      σ'.live = (buf, 12800) :: σ.live ∧ NoWrap buf 12800 ∧
      (∀ i < 12800, (σ.own (buf + BitVec.ofNat 64 i) ∨
          (st.data.dmem.get? (buf + BitVec.ofNat 64 i)).isNone) ∧
        ¬ σ'.own (buf + BitVec.ofNat 64 i) ∧ ¬ scratchRet st.data S' (buf + BitVec.ofNat 64 i)) ∧
      ∀ e < 1600, WordAt st'.data.dmem (buf + BitVec.ofNat 64 (8 * e)) 8
        (wordOf st.data.dmem (W + BitVec.ofNat 64 (8 * c + 24 * e)) 8)) st := by
  have hWM : Mapped st.data.dmem W 38400 := fun i hi ↦
    (hW _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).2.1
  have hF8 : F - 8#64 + 8#64 = F := BitVec.sub_add_cancel _ _
  refine malloc_callR (hE.malloc σ) hpc hOn hpre (by rw [hrdi]; decide) hdf
    fun st1 σ1 hpc1 hrsp1 hsv1 hdf1 hf1 ha ↦ ?_
  have hpc1' : st1.pc = Host.addrOf kT := hpc1.trans hret
  have hrsp1' : rspOf st1.data = F := by rw [hrsp1, hrsp, hF8]
  have hfrM1 : Mapped st1.data.dmem (F - 8#64) 33896 := fun i hi ↦
    hsv1.2 _ (hfrO _ (inRange_add (by decide) hi)) (hfrM i hi)
  have hrbx1 : reg st1.data .rbx = W := (hsv1.1 .rbx rfl).trans hrbx
  have hWM1 : Mapped st1.data.dmem W 38400 := fun i hi ↦
    hsv1.2 _ (hW _ (inRange_add (by decide) hi)).1 (hWM i hi)
  rcases ha with ⟨h0, -, href⟩ | ⟨hne, hh, hl⟩
  · -- A null block: `handle_error`.
    exact .done _ (.inl ⟨_, hs, ⟨hpc1', h0, (hcopy _ _ hpc1' hrsp1' hfrM1 hfrN rfl hrbx1 hWM1 hWN (fun _ ↦ href) (fun h ↦ absurd h0 h)
      (fun p h ↦ hE.stk_in _ p (hFr p h)) (fun p h ↦ hE.inp _ p (hWI p h)) fun h ↦ absurd h0 h).monoR fun _ h ↦ (h.resolve_right fun h' ↦ h'.1 h0).2⟩, href⟩)
  set buf := reg st1.data .rax with hbufDef
  have h12800 : (reg st.data .rdi).toNat = 12800 := by rw [hrdi]; rfl
  rw [h12800] at hh hl
  obtain ⟨hbM, hbN, hbi⟩ := hh
  -- The weights' bytes as at the call: off the runtime's memory and the call's stack.
  have hWkeep : ∀ p, InRange W 38400 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    Frame.get_eq hf1 (hW p hp).1 (hW p hp).2.2 id (hW p hp).2.1
  -- The block apart from the weights: its bytes were the runtime's or unmapped.
  have hap : Apart W 38400 buf 12800 :=
    apart_of_not_inRange hWN (by decide) (by decide) fun i hi hin ↦ by
      obtain ⟨h1, h2, -⟩ := hW _ hin
      rcases (hbi i hi).1 with h | h | h
      · exact h1 h
      · exact not_isNone_of_isSome h2 h
      · exact h
  refine (hE.acc.run _ _ (hcopy _ _ hpc1' hrsp1' hfrM1 hfrN rfl hrbx1 hWM1 hWN (fun h ↦ absurd h hne) (fun _ ↦ ⟨hbM, hbN, hap⟩) (fun p h ↦ hE.stk_in _ p (hFr p h))
    (fun p h ↦ hE.inp _ p (hWI p h)) fun _ ↦ hE.live_in hf1.2.1 hf1.2.2.1 (by rw [hl]; exact List.mem_cons_self))).monoR
    fun st2 h ↦ h.imp (fun h ↦ absurd h.1 hne) fun ⟨_, hpc2, hreg2, hk2, hso2, hw2, hdf2⟩ ↦ ?_
  have hown1 : ∀ p, InRange buf 12800 p → ¬ σ1.own p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact (hbi i hi).2.1
  have hlive : (buf, 12800) ∈ σ1.live := by rw [hl]; exact List.mem_cons_self
  have hf2 : Frame rt σ1 σ1 (InRange buf 12800) (fun _ ↦ False) st1.data st2.data :=
    Frame.of_heap_writes hf1.2.1 hf1.2.2.1 hf1.2.2.2.2.2.1 hk2 hso2 hown1
      (fun p hp ↦ by obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp; exact hbM i hi)
      fun l hl i hi ↦ hf1.2.2.2.2.2.1.2.1 _ hlive l hl i hi
  refine ⟨σ1, buf, hne, hpc2, ?_, ?_, fun r hr ↦ ?_, hdf2.trans hdf1,
    (hf1.trans hf2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id, hl, hbN,
    fun i hi ↦ ⟨(hbi i hi).1.imp_right (Or.resolve_right · id), (hbi i hi).2⟩, fun e he ↦ ?_⟩
  · exact (hreg2 .rsp (by decide) (by decide) (by decide)).trans hrsp1'
  · exact hreg2 .rax (by decide) (by decide) (by decide)
  · have h1 : r ≠ .rcx := by rintro rfl; exact absurd hr (by decide)
    have h2 : r ≠ .rdx := by rintro rfl; exact absurd hr (by decide)
    have h3 : r ≠ .rsi := by rintro rfl; exact absurd hr (by decide)
    rw [hreg2 r h1 h2 h3]
    exact hsv1.1 r hr
  · rw [← wordOf_congr fun i hi ↦ hWkeep _ ?_]
    · exact hw2 e he
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)

end

end ProverX64V3Clmul.KeccakGkr.Skip
