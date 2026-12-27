module

public import ProverAsm.Commit.X64.Keep.SegCut
public import ProverAsm.Contract.Commit.MerklePublishLin
public import Elf.X64.Sym.AccFrame

/-!
# The cut after `Once::call` is the model's memory after the flags' allocation

A sink call that finds no flags ends its first segment right after `Once::call` returned (`ClaimCut`). The model's step
there is `pstep`: the flags allocated and clear, the claims' states unchanged.

- `KeptCut`: what `ClaimCut` does not say. No flags were allocated at the call's entry, and each byte that was data
  memory then, off the call's stack, none of the runtime's and not one of the `OnceLock`'s 20 bytes that hold its
  words, is as it was. `ClaimCut` alone leaves the lock's 4 bytes of padding (`+308` to `+311`) open: `OnceInitPost`
  allows a write to all 24 bytes. `MerkleSame` asks that those 4 bytes agree, so the cut needs them.
- `claim_seg1_kept`: `claim_seg1`, its `Once::call` returning at `ClaimCut` with `KeptCut`. The program's own steps
  before the call write only the stack (`step1Acc_frame`), and `Once::call` and its closure write 20 bytes of the lock
  (`callRet_same`).
- `cut_flags`: the lock holds a block with `absorb`'s count of flags. Each byte was the runtime's at the call's entry or
  not data memory then, so `RtFresh` puts it in the job's `Fresh`.
- `samePRep_publish`: memory with such a block represents the model's state after `pstep`. The block is at any address
  of `Arena`, the model's at `a`: `MerkleSame` relates the two allocations. The header words but the pointer agree.
- `claimCut_pstep`: so the memory at the cut represents the model's state after `pstep`, with `claimCut_sees`.
  `claim_pstep_read`: the run from the closure's entry to there.

Not here: the segment after the cut, other calls' steps between, and any field of `SinkCodeSteps`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)
open ProverAsm.Commit.X64.Once (closureFrame)
open ProverX64V3Clmul.KeccakGkr (inRange_num)

@[expose] public section

/-! ## The memory a cold claim keeps up to the cut -/

/-- **A confined run leaves every byte outside its write set as it was.** -/
theorem eventually_accFrame [Host] {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1Acc Rd Wr Host.exe) P s) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' ↦ P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr) s := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl⟩
  | step s mid h _ ih =>
    exact .step _ _ (step1Acc_frame h) fun s1 ⟨hm, hs⟩ ↦
      (ih s1 hm).monoR fun _ ⟨hp, hs'⟩ ↦ ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq)⟩

section
variable [Host] {rt : Runtime} {Sc n : Nat} {σ : RtState} {mi : MachineData}

/-- **`Once::call` on no flags keeps** what was data memory at `initialize`'s entry `mi`, off its stack, none of the
runtime's and not one of the 20 bytes of the lock's words: std's code writes the `Once` word and its stack, and the
closure the box's two words and the memory the runtime gives. -/
theorem callRet_same (h : OnceInitPre rt (OnceInit.initStack Sc) σ n none mi) {st2 st3 : MachineState}
    (a : OnceInit.AtCall mi st2.data) (hr : RetOf (OnceInit.CallRet rt Sc n σ mi) st2.data st3) {q : BitVec 64}
    (hs : ¬ scratchRet mi (OnceInit.initStack Sc) q) (ho : ¬ σ.own q) (hm : (mi.dmem.get? q).isSome)
    (hl : ¬ InRange (reg mi .rdi) 20 q) : st3.data.dmem.get? q = mi.dmem.get? q := by
  obtain ⟨-, -, -, -, hpost3, -⟩ := hr
  obtain ⟨m1, m2, hcb, -, hpost, -, -, hs23⟩ := hpost3 (OnceInit.once_pre h a).2.2.2.1
  obtain ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, hs21, -⟩ := hcb
  obtain ⟨-, σ', p, hpost, -⟩ := hpost
  obtain ⟨hT, htop, hreg, -⟩ := OnceInit.nums h
  have hnw := (hreg _ List.mem_cons_self).1
  simp only at hnw
  have hsq := fun h' ↦ hs ((OnceInit.sr_iff h q).2 h')
  have hj' : j ≤ 112 := hj
  -- the `Once` word is among the 20 bytes
  have hw : ¬ InRange (off (reg mi .rdi) 16) 4 q := fun h' ↦ by
    have := (OnceInit.word_lock h h').2
    exact hl ((inRange_num rfl (by omega)).2 (by omega))
  have e3 : st3.data.dmem.get? q = m2.dmem.get? q := hs23 q fun h' ↦ by
    rcases h' with h' | h'
    · rw [a.rdi] at h'; exact hw h'
    · have := OnceInit.once_scratch h a h'; exact hsq (by omega)
  have e2 : m2.dmem.get? q = m1.dmem.get? q := hpost.2.2.2.1 q fun h' ↦ by
    rcases h' with h' | h' | (h' | h') | h'
    · exact ho h'
    · have := (OnceInit.callback_nums h a hj hrsp1).2.2.2 q h'; exact hsq (by omega)
    · exact hs (OnceInit.frame_scratch h (o := 24) (len := 8) (by omega) h')
    · exact hl (by unfold InRange at h' ⊢; omega)
    · have := hk21 q (a.kept q hm)
      rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
  have e1 : m1.dmem.get? q = st2.data.dmem.get? q := hs21 q fun h' ↦ by
    rcases h' with h' | h'
    · have := OnceInit.once_frame h a h'; exact hsq (by omega)
    · rw [a.rdi] at h'; exact hw h'
  have e0 : st2.data.dmem.get? q = mi.dmem.get? q := a.same q fun h' ↦
    hs (OnceInit.frame_scratch h (o := 0) (len := 48) (by omega) (by rwa [off, BitVec.add_zero]))
  exact e3.trans (e2.trans (e1.trans e0))

end

/-- **What a claim that finds no flags keeps up to the cut**, entered at `m` with `S` bytes of stack and the runtime at
`σ₀`, for the builder at `p`: no flags allocated at the entry, and every byte that was data memory then, off the stack,
none of the runtime's and none of the 20 bytes of the `OnceLock`'s words, as it was. -/
def KeptCut (p : BitVec 64) (S : Nat) (σ₀ : RtState) (m : MachineData) (d : DataMem) : Prop :=
  ¬ OnceDone p m.dmem ∧ ∀ q, ¬ scratchRet m S q → ¬ σ₀.own q → (m.dmem.get? q).isSome →
    ¬ InRange (p + BitVec.ofNat 64 mbFlagsPtr) 20 q → d.get? q = m.dmem.get? q

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {Rd Wr : BitVec 64 → Prop} {m : MachineData}

/-- **The first segment, with what it keeps**: `claim_seg1`, its `Once::call` returning at `ClaimCut` with `KeptCut`. -/
theorem claim_seg1_kept {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hb : rt.budget ≤ Sc) (hσ : rt.pre σ0) (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ S)
    (hRd : ∀ q, callRd S m q → Rd q) (hWr : ∀ q, callWr S m q → Wr q) :
    Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s ∨
      OnceCallIn Host.exe rt Rd Wr s fun s' ↦ AtStop s' ∨
        (ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s' ∧
          KeptCut (word m.dmem (reg m .rdi)) S σ0 m s'.data.dmem)) ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hS : Absorb.fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSc
  -- to `c8`, writing only the stack
  refine ((eventually_accFrame (claim_prefixR (tr := step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
    (fun _ _ h ↦ h) hpc hkc hpa hst hdm hdnw hpre hS (fun _ h ↦ h) fun _ h ↦ h)).of_imp fun _ _ h ↦ step1Acc_iff.mp
      (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr (.inl hq))) (fun q hq ↦ hWr q (.inl hq)) h)).bindR
    fun s8 ⟨hs, hsame8⟩ ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hA⟩
  · exact .done _ (.inl hs)
  obtain ⟨hW, hR⟩ := first_call (S := S) ht
  have h := hpre m1 ht
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hL : Absorb.LiftL S m1 (step1In Host.exe Rd Wr) := fun _ _ h ↦ step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (hR q (.inr (.inl hq)))) (fun q hq ↦ hWr q (hW q (.inl hq))) h)
  -- to the call of `initialize`, writing only the stack
  refine ((eventually_accFrame (Absorb.c8_callR (tr := step1Acc (Absorb.leadRd S m1) (scratchRet m1 S) Host.exe)
    (fun _ _ h ↦ h) hpa h hS hSc hA)).of_imp fun _ _ h ↦ hL _ _ h).bindR fun s ⟨hs, hsame⟩ ↦ ?_
  rcases hs with hs | ⟨g, hA⟩ | ⟨n, hl, hpi0, hc, hres⟩
  · exact .done _ (.inl hs)
  · exact (Absorb.c13_stepR hL hpa h hS hA).monoR fun _ h ↦ h.imp_right fun h ↦ .inl ⟨m1, ht, h⟩
  obtain ⟨mi, pc⟩ := s
  subst hl
  have hmi : ∀ q, ¬ scratchRet m S q → mi.dmem.get? q = m.dmem.get? q := fun q hq ↦
    (hsame q fun h ↦ hq (hsr q h)).trans (hsame8 q hq)
  have hp : reg m1 .rdi = word m.dmem (reg m .rdi) := ht.2.2.1
  have hrdi : reg mi .rdi = word m.dmem (reg m .rdi) + BitVec.ofNat 64 mbFlagsPtr := by rw [hc.rdi, hp]; rfl
  -- no flags at the entry
  have hcold : ¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem := fun ho ↦ by
    have hw : wordOf mi.dmem (off (reg mi .rdi) 16) 4 = 3 := hpi0.2.2.2.2.1.2
    have e : wordOf mi.dmem (off (reg mi .rdi) 16) 4 =
        wordOf m.dmem (word m.dmem (reg m .rdi) + BitVec.ofNat 64 mbOnce) 4 := by
      have ea : off (reg mi .rdi) 16 = word m.dmem (reg m .rdi) + BitVec.ofNat 64 mbOnce := by
        rw [hrdi, off, add_ofNat_add]; rfl
      rw [ea]
      refine wordOf_congr fun i hi ↦ hmi _ fun hs ↦ ?_
      rw [add_ofNat_add, ← hp] at hs
      exact (Absorb.p_mine h (i := mbOnce + i) (by unfold mbOnce; omega)).2.2.1
        (by unfold scratchRet at hs ⊢; rwa [Sink.rspOf_tail ht])
    rw [e] at hw
    exact absurd (ho.symm.trans hw) (by decide)
  obtain ⟨hW', hR'⟩ := Absorb.once_init_in (Absorb.apre_rt h) hSc hc
  refine (OnceInit.once_init_to hpi hpi0 fun _ _ h ↦ step1Acc_iff.mp (Kraken.Effects.AllAcc.mono
    (fun q hq ↦ hRd q (hR q (hR' q hq))) (fun q hq ↦ hWr q (hW q (hW' q hq))) h)).monoR fun s hs ↦ ?_
  rcases hs with ⟨hn, -⟩ | ⟨-, a, hl, hret⟩
  · exact (hn rfl).elim
  refine .inr (.inr (Absorb.onceCallIn_mono (fun q hq ↦ hRd q (hR q (hR' q hq))) (fun q hq ↦ hWr q (hW q (hW' q hq)))
    (fun s' hs' ↦ ?_) (OnceInit.once_call_in (Once.closure_specIn hpf hb) hσ hpi0 a hl)))
  refine hs'.symm.imp_right fun hs' ↦ ⟨⟨m1, ht, n, mi, hc, hpi0, .of_ret hpi0 a hret hs', hres⟩, hcold,
    fun q h1 h2 h3 h4 ↦ ?_⟩
  refine (callRet_same hpi0 a hs' (fun hs ↦ h1 (hsr q (Finish.callee_stack (Absorb.apre_rt h) hSc hc.rsp hs).1)) h2
    (by rw [hmi q h1]; exact h3) (by rw [hrdi]; exact h4)).trans (hmi q h1)

/-! ## The block at the cut -/

/-- **The flags at the cut**, the flags none at the entry (`fp = none`): the `OnceLock` holds `numLeaves / n` flags for
blocks of `n = 2 ^ b` rows, in a block that does not wrap around, each byte the runtime's at the entry or not data
memory then. The count is `absorb`'s, from the rows it was handed. -/
theorem cut_flags {ka ki Sc : Nat} (hfp : fp = none) {s : MachineState}
    (hs : ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s) :
    ∃ f b n, OnceLockAt s.data.dmem (off (word m.dmem (reg m .rdi)) 288) (some (f, n)) ∧ NoWrap f n ∧
      2 ^ b = 8 * xs.length / st.leaves.rowBytes ∧ n = st.numLeaves >>> b ∧
      ∀ i < n, σ0.own (f + BitVec.ofNat 64 i) ∨ (m.dmem.get? (f + BitVec.ofNat 64 i)).isNone := by
  obtain ⟨m1, ht, n, mi, hc, hpi0, hbk, hres⟩ := hs
  -- the return of `initialize` in the memory of the cut
  obtain ⟨g, hA⟩ := hres ⟨{ s.data with regs := s.data.regs.set64 .rsp (rspOf mi + 8#64) }, retOf mi⟩
    (hbk.ret_of rfl (by
      show (s.data.regs.set64 .rsp (rspOf mi + 8#64)).get64 .rsp = _
      rw [get64_set64_self]) (fun r hr ↦ get64_set64_ne _ _ (by rintro rfl; cases hr)) rfl rfl)
  obtain ⟨-, hsh, hbl, ⟨σ, ⟨f, n'⟩, -, -, hol, hnw, -, hfresh, -⟩, -⟩ := hA.p
  obtain ⟨e, hf⟩ := hfresh hfp
  rw [ht.2.2.1] at hol
  refine ⟨f, (g 25).toNat, n', hol, hnw, hbl.1.symm.trans hsh.2.2.1, e.trans hbl.2.2.2.2, fun i hi ↦ ?_⟩
  rcases (hf.1.2.2 i hi).1 with h | h | h
  · exact .inl h
  · rw [ht.1] at h; exact .inr h
  · exact h.elim

end

/-! ## The representation after the allocation -/

/-- **The Merkle sink's representation, the flags' publication apart**: `sameRep` with the run invariant `MQP`. -/
def samePRep (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (M : DataMem)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s ∧ ∃ d, MerkleSame p Arena Free d s.1 ∧
    (∀ q, MerkleOwn p base units uptr N cut tabs q → J q) ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}

/-- **The allocation keeps the run invariant**, by any claim for any task. -/
theorem mqP_pstep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat)
    {s : DataMem × (Claim → MLoc)} (h : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    MQP cx p base units uptr N cut lh tabs Arena Free first0 wt
      (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s) := by
  obtain ⟨hi, d0, x, hR, hout, h1⟩ := h
  obtain ⟨hk, hs⟩ := pstep_foot (cx := cx) (p := p) (Arena := Arena) (a := a) t (s.1, s.2 c)
  refine ⟨inv_of_read hi hk fun q hq ↦ hs q (merkleRead_not_hdrW hi hq) fun h ↦
    (hi.1 q (merkleRead_own hq)).1 (by rw [eq_add_of_inRange h]; exact hfa.2 _ h), d0, x, ?_, hout,
    by rw [pstep_snd]; exact h1⟩
  rcases hR with hR | hR
  · rcases rep_pstep hfa c t hR with h | h
    · exact .inr h.2.2.2
    · rw [h.2]; exact .inl hR
  · rw [pub_pstep hL _ c t hR]; exact .inr hR

/-- **Memory with the flags allocated represents the model after `pstep`.** From memory `M` with no flags that
represents `s`, `M'` has the job's bytes of `M` but the 20 of the `OnceLock`'s words; the lock holds a block of `G0`
clear bytes at `f`, anywhere in `Arena`. Then `M'` represents the model's state after its allocation at `a`, the claims'
states the same. The renaming: `M'` agrees on the job's bytes with the allocation at `f` on the memory that `M` agrees
with. -/
theorem samePRep_publish (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt
      (merkleJ p base units uptr N cut tabs) (merkleHeap p) M s) (hcold : ¬ OnceDone p M) {f : BitVec 64}
    (hf : NoWrap f cx.G0 ∧ ∀ i < cx.G0, Arena (f + BitVec.ofNat 64 i))
    (hw : WordAt M' (p + BitVec.ofNat 64 mbOnce) 4 0) (hp : WordAt M' (p + BitVec.ofNat 64 mbFlagsPtr) 8 f.toNat)
    (hn : WordAt M' (p + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0)
    (hz : ∀ i < cx.G0, M'.get? (f + BitVec.ofNat 64 i) = some 0)
    (hk : ∀ q, merkleJ p base units uptr N cut tabs q → ¬ InRange (p + BitVec.ofNat 64 mbFlagsPtr) 20 q →
      M'.get? q = M.get? q) (c : Claim) {t : Nat} (ht : t < cx.G0) :
    liftStep c (pstep cx p Arena (fun _ ↦ a) t) s = (initFlags cx p (fun _ ↦ a) s.1, s.2) ∧
      samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
        (merkleHeap p) M' (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s) := by
  obtain ⟨hq, d, hd, hO, ha⟩ := h
  have hhdr : ∀ i < mbBytes, d.get? (p + BitVec.ofNat 64 i) = M.get? (p + BitVec.ofNat 64 i) := fun i hi ↦
    (ha _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))).symm
  have hcs : ¬ OnceDone p s.1 := fun ho ↦
    hcold ((hdr_words (cx := cx) (Arena := Arena) hhdr).1.mp (hd.once_iff.mpr ho))
  -- the model's step
  have he : liftStep c (pstep cx p Arena (fun _ ↦ a) t) s = (initFlags cx p (fun _ ↦ a) s.1, s.2) := by
    obtain ⟨-, d0, x, hR, -, -⟩ := hq
    have hl : s.2 c t = none := by
      cases hc : s.2 c t with
      | none => rfl
      | some pc =>
        obtain ⟨-, hx, hn⟩ := (repP_run hR).1.1 c t pc hc
        exact absurd (hx ▸ atStart_of_cold hL hR hcs ht) hn
    have hs : ¬ Skip cx p Arena s.1 t := fun h ↦ h.elim (Nat.not_le.mpr ht) fun h ↦ hcs h.1
    refine Prod.ext ?_ (pstep_snd _ c t s)
    show (pstep cx p Arena (fun _ ↦ a) t (s.1, s.2 c)).1 = _
    unfold pstep preClaim
    rw [ite_eq_left ⟨hl, hs⟩]; dsimp only; rw [ite_eq_right hcs]
  refine ⟨he, mqP_pstep hL hfa c t hq, initFlags cx p (fun _ ↦ f) d, ?_, hO, fun q hb ↦ ?_⟩
  · rw [he]
    exact (initFlags_same hL hf hd).trans (initFlags_two hL hf hfa s.1)
  -- the heap is the block at `f`
  have hheap : merkleHeap p M' = [(f, cx.G0)] := by
    have e : flagsPtr p M' = f := by unfold flagsPtr; rw [hp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e' : flagsLen p M' = cx.G0 := hn.2
    unfold merkleHeap
    rw [ite_eq_left hw.2, e, e']
  have hin : ∀ {o k : Nat} {q : BitVec 64}, InRange (p + BitVec.ofNat 64 o) k q →
      q = p + BitVec.ofNat 64 o + BitVec.ofNat 64 (q - (p + BitVec.ofNat 64 o)).toNat := fun h ↦ eq_add_of_inRange h
  rcases hb with hb | ⟨b, hb, hqb⟩
  swap
  · rw [hheap, List.mem_singleton] at hb
    subst hb
    rw [eq_add_of_inRange hqb, hz _ hqb, init_flag hL hf.2 d hqb]
  have hA : ¬ Arena q := by
    rcases hb with hb | hb
    · exact (hq.1.1 q hb).1
    · obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW hb
      exact (hL.hdr i hi).2.1
  rw [initFlags_get]
  by_cases h1 : (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4
  · rw [ite_eq_left h1, hin h1, WordAt.byte hw h1]; simp
  rw [ite_eq_right h1]
  by_cases h2 : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8
  · rw [ite_eq_left h2]
    exact (congrArg M'.get? (hin h2)).trans (WordAt.byte hn h2)
  rw [ite_eq_right h2]
  by_cases h3 : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8
  · rw [ite_eq_left h3]
    exact (congrArg M'.get? (hin h3)).trans (WordAt.byte hp h3)
  rw [ite_eq_right h3, ite_eq_right fun hr ↦ hA (by rw [eq_add_of_inRange hr]; exact hf.2 _ hr)]
  refine (hk q hb fun hr ↦ ?_).trans (ha q (.inl hb))
  -- the 20 bytes are the three words
  have hr : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 20 := hr
  have := p.isLt
  have := q.isLt
  simp only [mbOnce, mbFlagsLen, mbFlagsPtr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 h3 hr
  omega

end

/-! ## The cut -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **The representation for the job with the read bytes, the publication apart** (`readRep`), at the window `w`. -/
def readPRep (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (w : Nat) : DataMem → DataMem × (Claim → MLoc) → Prop :=
  samePRep cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (readJ m0 lanes pin)
    (merkleHeap (frameAt m0 1344))

/-- **The return of `Once::call` on no flags is the model's allocation.** A call of the sink with the read bytes in its
job, entered at `m` from the runtime's state `σ₀`, its memory representing the model's state `s0`. At the cut after
its `Once::call` (`ClaimCut`, `KeptCut`: `claim_seg1_kept`), the memory represents the model's state after `pstep` of
the call's block, by any claim `c`: the flags allocated at the model's address `a`, the claims' states the same. The
machine's block is at some `f`. Its `G0` bytes are clear and in `keepArena`: each was the runtime's or not data memory
at the call's entry, and the job's `Fresh` holds those (`RtFresh`). `σ'` is the runtime's state there
(`claimCut_sees`). -/
theorem claimCut_pstep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {w : Nat}
    {σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hR : reg m .rdi = frameAt m0 296 ∧ word m.dmem (frameAt m0 296) = frameAt m0 1344)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ₀ k first xs m)
    {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hfp : fp = flagsOf (frameAt m0 1344) m.dmem)
    (hA : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ₀ st np up ups fp done first xs m1)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) {Sc ka ki : Nat}
    {s : MachineState} (hs : ClaimCut rt Ss Sc σ₀ st np up ups fp done first xs ka ki m s)
    (hks : KeptCut (frameAt m0 1344) Ss σ₀ m s.data.dmem) (c : Claim) :
    let s1 := liftStep c (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a)
      (first / 2 ^ cx.sh.b)) s0
    s1 = (initFlags cx (frameAt m0 1344) (fun _ ↦ a) s0.1, s0.2) ∧
      readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1 ∧
      ∃ σ' f, SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
          (merkleHeap (frameAt m0 1344)) xs σ' m s.data.dmem ∧ KeepsLive σ₀ σ' ∧ SameThreads σ₀ σ' ∧
        merkleHeap (frameAt m0 1344) s.data.dmem = [(f, cx.G0)] ∧ (f, cx.G0) ∈ σ'.live ∧ (f, cx.G0) ∉ σ₀.live ∧
        NoWrap f cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (f + BitVec.ofNat 64 i) ∧
          s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 := by
  obtain ⟨σ', f', n', hsees, hkl, hth, hheap, hl, hnl, hz⟩ := claimCut_sees hR hpre hs
  obtain ⟨-, -, -, -, -, hInv, ⟨hxs, d0, x, hRep, hst, -⟩, -, hfit, -, -, hsJ, hJo, -, -, -, -, -, -, hfr, -⟩ := hpre
  obtain ⟨hcold, hkept⟩ := hks
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hR.1]; exact hR.2
  have hL := layout_of_pin h hS hps
  -- the block that the lock holds
  obtain ⟨f, b, n, hol, hnw, hb, hn, hbytes⟩ := cut_flags (by
    rw [hfp]; unfold flagsOf; exact ite_eq_right hcold) hs
  rw [hword] at hol
  -- its count is `G0`
  have hG : n = cx.G0 := by
    let m1 : MachineData := { m with regs := m.regs.set64 .rdi (word m.dmem (reg m .rdi)) }
    have ht : Sink.Tail m m1 := ⟨rfl, rfl, by
      show (m.regs.set64 .rdi (word m.dmem (reg m .rdi))).get64 .rdi = _
      rw [get64_set64_self], fun r hr ↦ get64_set64_ne _ _ (Ne.symm hr)⟩
    have hA1 := hA m1 ht
    have hrd : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans hword
    obtain ⟨-, -, -, hlf, -, -, -, -, hNU, -⟩ := Absorb.apre_b hA1
    rw [hrd] at hlf hNU
    have hN : st.numLeaves = 2 ^ cx.sh.h := by
      rw [hcx.hh, ← inv_leaves hInv]
      exact (wordOf_of_usizeAt hNU).symm
    have hrb : st.leaves.rowBytes = 8 * rwOf m0 := by
      show _ = (builder0 lanes m0).leaves.rowBytes
      rw [← inv_rows hInv]
      exact (wordOf_of_usizeAt hlf.1).symm
    have hrw := (log_rw_pos h).2
    have hlen : 8 * xs.length = 2 ^ cx.sh.b * (8 * rwOf m0) := by
      rw [hxs, hcx.hb]
      show 8 * ((List.range (2 ^ keepLog T m0 * rwOf m0)).map _).length = 2 ^ keepLog T m0 * (8 * rwOf m0)
      rw [List.length_map, List.length_range, Nat.mul_left_comm]
    rw [hrb, hlen, Nat.mul_div_cancel _ (by omega)] at hb
    have hbb : b = cx.sh.b := Nat.pow_right_injective (le_refl 2) hb
    rw [hn, hN, hbb, Nat.shiftRight_eq_div_pow, Nat.pow_div cx.sh.b_le_h (by decide)]
    rfl
  subst hG
  obtain ⟨hw0, hu, hu8, -⟩ := hol
  have hw : WordAt s.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbOnce) 4 0 := by
    have := hw0
    unfold off at this
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hp : WordAt s.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 f.toNat :=
    ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  have hnw8 : WordAt s.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 cx.G0 := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt hu8
    unfold off at this
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  -- it is the job's heap
  have hff : (f', n') = (f, cx.G0) := by
    have e : flagsPtr (frameAt m0 1344) s.data.dmem = f := by
      unfold flagsPtr; rw [hp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e' : flagsLen (frameAt m0 1344) s.data.dmem = cx.G0 := hnw8.2
    unfold merkleHeap at hheap
    rw [ite_eq_left hw.2, e, e'] at hheap
    exact (List.cons.inj hheap).1.symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hff
  -- in the job's `Fresh`
  have har : ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (f' + BitVec.ofNat 64 i) := fun i hi ↦
    hfr _ ((hbytes i hi).imp_right .inl)
  have hJm : ∀ q, readJ m0 lanes pin q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq
    · exact (hInv.1 q hq).2.2.2
    · by_cases hw : PtrWord (frameAt m0 1344) q
      swap
      · exact (hInv.1 q (.inl ⟨hdrW_slot hq, hw⟩)).2.2.2
      have := hInv.2.2.1 _ hw
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_add_of_inRange hw] at this
  obtain ⟨h1, h2⟩ := samePRep_publish hL hfa hM hcold ⟨hnw, har⟩ hw hp hnw8 hz (fun q hq hn ↦
    hkept q (fun hs ↦ hsJ q hs hq) (hJo q hq).1 (hJm q hq) hn) c (lt_of_atStart hRep hst)
  exact ⟨h1, h2, σ', f', hsees, hkl, hth, hheap, hl, hnl, hnw, fun i hi ↦ ⟨har i hi, hz i hi⟩⟩

/-- **The first segment of a cold claim ends at the model's allocation**, for a call with the read bytes in its job from
a state `σ₀` of the pool's machine (`hsees`, `hlive` as in `claim_cut_read`), its memory representing `s0`: from the
closure's entry, each step one instruction within `Rd` and `Wr`, to a stop, to the claim's `xchgb`, or to a state from
which one `Once::call` ends in a stop or at the cut, where memory represents the model's state after `pstep`. -/
theorem claim_pstep_read {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {w : Nat} {σ σ₀ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) (c : Claim)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    ∃ (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool),
      Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨
        ClaimAt rt Ss σ₀ st pin.np pin.up pin.ups fp done first xs ka m s ∨
        OnceCallIn Host.exe (rt.at σ₀) Rd Wr s fun s' ↦ AtStop s' ∨
          (ClaimCut rt Ss Sc σ₀ st pin.np pin.up pin.ups fp done first xs ka ki m s' ∧
            readPRep cx σ0 T sc lanes m0 pin w s'.data.dmem (liftStep c (pstep cx (frameAt m0 1344)
              (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (first / 2 ^ cx.sh.b)) s0) ∧
            (liftStep c (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a)
              (first / 2 ^ cx.sh.b)) s0).2 = s0.2)) ⟨m, (keepSink m0).entry⟩ := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  obtain ⟨d0, x, -, -, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre) hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  refine ⟨x.1, flagsOf (frameAt m0 1344) m.dmem, flagsDone (frameAt m0 1344) m.dmem,
    (claim_seg1_kept (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre.1.1 (by rw [hrdi]; exact hI.envm)
      (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs hRd hWr).monoR fun s hs ↦ ?_⟩
  refine hs.imp_right (Or.imp_right fun hs ↦ Absorb.onceCallIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s' hs' ↦ ?_) hs)
  refine hs'.imp_right fun ⟨hc, hk⟩ ↦ ?_
  rw [hword] at hk
  obtain ⟨h1, h2, -⟩ := claimCut_pstep h hS hps hcx hfa ⟨hrdi, hI.env⟩ hpre rfl hA hM hc hk c
  exact ⟨hc, h2, by rw [h1]⟩

end

end

#guard_axioms callRet_same
#guard_axioms claim_seg1_kept
#guard_axioms cut_flags
#guard_axioms samePRep_publish
#guard_axioms claimCut_pstep
#guard_axioms claim_pstep_read

end ProverAsm.Commit.X64.Keep
