module

public import ProverX64V3Clmul.KeccakGkr.Skip.InitCall
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# An empty slot's weights, from `b7` to `b35` (x86-64)

`SkipBlock::new(weights)`'s three weight vectors: the weights' length check and the first `malloc`
(`weights_call`), then for each vector its allocation and copy (`alloc_step`), the second and third
after the previous vector's header in the frame (`hdr_call`). The runs are anchored at Closure1's
entry `m0`: a `Frame` from `m0` gives each `malloc` the runtime's precondition
(`RtPre.of_frame_below`), and every write is on `m0`'s stack or in a block the runtime owned or that
was unmapped in `m0`.

- `NewVec`: a new weight vector; `NewVec.of_frame`, kept by a later run that writes elsewhere.
- `alloc_step`: one allocation and copy, from `malloc`'s entry.
- `init_run`: from `b7` to `b35`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **A new weight vector** at `b`, in memory `d` with the runtime in state `σ`, after a run from
`m0` with the runtime in state `σ0`: nonzero, `12800` bytes of data memory not wrapping around, each
the runtime's or unmapped in `m0` and not the runtime's in `σ`, holding word `c` of each of the
first `1600` entries (`24` bytes) of the weights `W` in `m0`. -/
structure NewVec (σ0 σ : RtState) (m0 : MachineData) (W : BitVec 64) (c : Nat) (b : BitVec 64)
    (d : DataMem) : Prop where
  ne : b ≠ 0
  mapped : Mapped d b 12800
  noWrap : NoWrap b 12800
  fresh : ∀ i < 12800,
    σ0.own (b + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isNone
  notOwn : ∀ i < 12800, ¬ σ.own (b + BitVec.ofNat 64 i)
  words : ∀ e < 1600, WordAt d (b + BitVec.ofNat 64 (8 * e)) 8
    (wordOf m0.dmem (W + BitVec.ofNat 64 (8 * c + 24 * e)) 8)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ σ' : RtState} {m0 m m' : MachineData}
  {W b : BitVec 64} {c : Nat} {d : DataMem}

/-- **A new vector after a later run** that neither writes its bytes nor gives them to the
runtime. -/
theorem NewVec.of_frame {V G : BitVec 64 → Prop} (hv : NewVec σ0 σ m0 W c b m.dmem)
    (hf : Frame rt σ σ' V G m m') (hV : ∀ i < 12800, ¬ V (b + BitVec.ofNat 64 i))
    (hG : ∀ i < 12800, ¬ G (b + BitVec.ofNat 64 i)) : NewVec σ0 σ' m0 W c b m'.dmem where
  ne := hv.ne
  mapped := fun i hi ↦ hf.1 _ (fun h ↦ h.elim (hv.notOwn i hi) (hG i hi)) (hv.mapped i hi)
  noWrap := hv.noWrap
  fresh := hv.fresh
  notOwn := fun i hi ho ↦ by
    rcases hf.2.2.2.2.1 _ ho with h | h | h
    · exact hv.notOwn i hi h
    · exact not_isNone_of_isSome (hv.mapped i hi) h
    · exact hG i hi h
  words := fun e he ↦ (hv.words e he).of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf.get_eq (hv.notOwn _ (by omega)) (hV _ (by omega)) (hG _ (by omega))
      (hv.mapped _ (by omega))

/-- A new vector's bytes are off `m0`'s stack. -/
theorem NewVec.not_scratchRet {T : Nat} (hv : NewVec σ0 σ m0 W c b d) (h0 : RtPre rt T σ0 m0) :
    ∀ i < 12800, ¬ scratchRet m0 T (b + BitVec.ofNat 64 i) := fun i hi hs ↦ by
  rcases hv.fresh i hi with h | h
  · exact h0.2.2.2.1 _ hs h
  · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 hs) h

omit [Kraken.Labels] in
/-- A new vector in `d` is apart from a block of `n` bytes that were the runtime's in `σ` or
unmapped in `d`. -/
theorem NewVec.not_inRange (hv : NewVec σ0 σ m0 W c b d) {b' : BitVec 64} {n : Nat}
    (hb' : ∀ i < n, σ.own (b' + BitVec.ofNat 64 i) ∨ (d.get? (b' + BitVec.ofNat 64 i)).isNone) :
    ∀ i < 12800, ¬ InRange b' n (b + BitVec.ofNat 64 i) := fun i hi hin ↦ by
  obtain ⟨i', hi', he⟩ := eq_add_of_inRange hin
  rcases hb' i' hi' with h | h
  · exact hv.notOwn i hi (by rw [he]; exact h)
  · exact not_isNone_of_isSome (hv.mapped i hi) (by rw [he]; exact h)

end

variable [Host] {k : Nat}

/-- **An allocation and a weight copy, from Closure1's entry `m0`**: `alloc_copy` at `malloc`'s
entry, `j` bytes below `m0`'s RSP, after a run from `m0` whose writes `V` are on `m0`'s stack or
were the runtime's or unmapped in `m0`; the frame's `33896` bytes from `F - 8` on `m0`'s stack, the
weights' `38400` bytes data memory off it and not the runtime's in `m0`. A stop, or at `kE` a new
vector `buf` (`NewVec`), live; the run's effect a `Frame` from the call and from `m0`; the frame
unchanged; `buf`'s bytes the runtime's or unmapped at the call. -/
theorem alloc_step {E : RunCfg} {rt : Runtime} {S S' j : Nat} {In : BitVec 64 → Prop} {c kT kE : Nat}
    (hc : c < 3) (hs : LibSite.c "malloc" (Host.addrOf kT) VecExit ∈ skipCalls k) (hcopy : ∀ Rd Wr, CopyGoal Rd Wr c kT kE) {σ0 σ : RtState} {m0 : MachineData}
    {V : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) (h0 : RtPre rt S σ0 m0) {F W : BitVec 64} {st : MachineState}
    (hf : Frame rt σ0 σ V (fun _ ↦ False) m0 st.data)
    (hV : ∀ p, V p → scratchRet m0 S p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone)
    (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf kT)
    (hrsp : rspOf st.data = F - 8#64) (hj : (F - 8#64).toNat + j = (rspOf m0).toNat)
    (hS : S' + j ≤ S) (hrdi : reg st.data .rdi = 12800#64) (hrbx : reg st.data .rbx = W)
    (hdf : CallRule st.data) (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hWN : NoWrap W 38400)
    (hW : ∀ p, InRange W 38400 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p) (hWI : ∀ p, InRange W 38400 p → In p) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨ ∃ σ' buf,
      st'.pc = Host.addrOf kE ∧ rspOf st'.data = F ∧ reg st'.data .rax = buf ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ st'.data.df = false ∧
      Frame rt σ0 σ' (fun p ↦ V p ∨ scratchRet m0 S p ∨ InRange buf 12800 p) (fun _ ↦ False)
        m0 st'.data ∧
      Frame rt σ σ' (fun p ↦ scratchRet m0 S p ∨ InRange buf 12800 p) (fun _ ↦ False)
        st.data st'.data ∧
      (∀ p, InRange (F - 8#64) 33896 p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      σ'.live = (buf, 12800) :: σ.live ∧ NewVec σ0 σ' m0 W c buf st'.data.dmem ∧
      ∀ i < 12800, σ.own (buf + BitVec.ofNat 64 i) ∨
        (st.data.dmem.get? (buf + BitVec.ofNat 64 i)).isNone) st := by
  have hS0 : S ≤ (rspOf m0).toNat := h0.1.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := h0.1.2.1
  have hj' : (rspOf st.data).toNat + j = (rspOf m0).toNat := by rw [hrsp]; exact hj
  have hsc : ∀ p, scratch st.data S' p → scratchRet m0 S p := fun p ↦ scratch_below hS0 htop hj' hS
  have hpre : RtPre rt S' σ st.data := RtPre.of_frame_below h0 hf hj' hS fun _ h ↦ h.elim
  have hfrM : Mapped st.data.dmem (F - 8#64) 33896 := fun i hi ↦
    hf.stk' h0 (hfr _ (inRange_add (by decide) hi))
  -- A byte on `m0`'s stack is not the runtime's.
  have hown : ∀ p, scratchRet m0 S p → ¬ σ.own p := fun p hp ho ↦ by
    rcases hf.2.2.2.2.1 p ho with h | h | h
    · exact h0.2.2.2.1 p hp h
    · exact not_isNone_of_isSome (RtPre.scratchRet_mapped h0 hp) h
    · exact h
  -- The weights' bytes: not the runtime's, unchanged since `m0`.
  have hWst : ∀ p, InRange W 38400 p → ¬ σ.own p ∧ st.data.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := hW p hp
      refine ⟨fun ho ↦ ?_, hf.get_eq h1 (fun hv ↦ ?_) id h2⟩
      · rcases hf.2.2.2.2.1 p ho with h | h | h
        · exact h1 h
        · exact not_isNone_of_isSome h2 h
        · exact h
      · rcases hV p hv with h | h | h
        · exact h3 h
        · exact h1 h
        · exact not_isNone_of_isSome h2 h
  refine (alloc_copy (k := k) hE hc hs hcopy hpc hret hrsp hrdi hrbx hpre hdf hfrM hfrN (fun p hp ↦ hown p (hfr p hp)) hWN (fun p hp ↦
      ⟨(hWst p hp).1, by rw [(hWst p hp).2]; exact (hW p hp).2.1,
        fun h ↦ (hW p hp).2.2 (hsc p h)⟩) (hE.onStk hS0 htop hj' hS) hfr hWI).monoR
    fun st' h ↦ h.imp id
      fun ⟨σ', buf, hne, hpc', hrsp', hrax', hcs, hdf', hl, hlive, hbN, hbi, hw⟩ ↦
      ⟨σ', buf, hpc', hrsp', hrax', hcs, hdf', ?_, ?_, fun p hp ↦ ?_, hlive,
        ⟨hne, fun i hi ↦ ?_, hbN, fun i hi ↦ ?_, fun i hi ↦ (hbi i hi).2.1, fun e he ↦ ?_⟩,
        fun i hi ↦ (hbi i hi).1⟩
  · refine (hf.trans hl).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (hsc p h))
    · exact .inr (.inr h)
  · exact hl.mono (fun p h ↦ h.imp_left (hsc p)) fun _ h ↦ h
  · -- The frame: on `m0`'s stack, above the call's, apart from the block.
    have hpS : scratchRet m0 S p := hfr p hp
    have hpM : (st.data.dmem.get? p).isSome = true := hf.stk' h0 hpS
    refine hl.get_eq (hown p hpS) (fun h ↦ ?_) id hpM
    rcases h with h | h
    · rw [scratch_iff (by omega), hrsp] at h
      rw [ProverX64V3Clmul.Runtime.inRange_iff hfrN] at hp
      omega
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      rcases (hbi i hi).1 with h' | h'
      · exact hown _ hpS h'
      · exact not_isNone_of_isSome hpM h'
  · have h8 := (hw (i / 8) (by omega)).1 (i % 8) (Nat.mod_lt _ (by decide))
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at h8
  · rcases (hbi i hi).1 with h | h
    · rcases hf.2.2.2.2.1 _ h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    · exact hf.fresh_at h
  · have hq : wordOf st.data.dmem (W + BitVec.ofNat 64 (8 * c + 24 * e)) 8 =
        wordOf m0.dmem (W + BitVec.ofNat 64 (8 * c + 24 * e)) 8 :=
      ProverAsm.Runtime.wordOf_congr fun i hi ↦ (hWst _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_add (by decide) (by omega))).2
    rw [← hq]
    exact hw e he

/-- **An empty slot's weights** (`b7` to `b35`), from Closure1's entry `m0`: at `b7`, RSP `F`, RCX
`run` whose word `0` is the closure `initS` holding the weights `W` and their count `n`; after a
run from `m0` as in `alloc_step`, the frame's `33896` bytes from `F - 8` on `m0`'s stack, `j`
bytes below `m0`'s RSP, the weights' bytes data memory off it and not the runtime's in `m0`. A
stop, or at `b35`: three new vectors `wb c` (`NewVec`), pairwise apart and live;
RAX the last, RBX the weights; the first two vectors' headers at `F - 8 + 544` and
`F - 8 + 568`; the rest of the frame unchanged but for the return address at `F - 8`; the run's
effect a `Frame` from `m0`. -/
theorem init_run (hp : Placed code k) {E : RunCfg} {rt : Runtime} {S S' j : Nat} {In : BitVec 64 → Prop}
    {σ0 σ : RtState} {m0 : MachineData} {V : BitVec 64 → Prop} (hE : AllocRun E rt S' m0 S In) (h0 : RtPre rt S σ0 m0)
    {F run initS W : BitVec 64} {n : Nat} {st : MachineState}
    (hf : Frame rt σ0 σ V (fun _ ↦ False) m0 st.data)
    (hV : ∀ p, V p → scratchRet m0 S p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone)
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hrcx : reg st.data .rcx = run)
    (hrunM : Mapped st.data.dmem run 24) (hrunN : NoWrap run 24)
    (hiM : Mapped st.data.dmem initS 16) (hiN : NoWrap initS 16)
    (hrun : WordAt st.data.dmem run 8 initS.toNat) (hWa : WordAt st.data.dmem initS 8 W.toNat)
    (hn : WordAt st.data.dmem (initS + 8#64) 8 n) (hn16 : 1600 ≤ n)
    (hapR : Apart (F - 8#64) 33896 run 24) (hapI : Apart (F - 8#64) 33896 initS 16)
    (hWN : NoWrap W (24 * n))
    (hW : ∀ p, InRange W (24 * n) p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p)
    (hdf : st.data.df = false) (hal : F.toNat % 16 = 0)
    (hrI : ∀ p, InRange run 24 p → In p) (hiI : ∀ p, InRange initS 16 p → In p) (hWI : ∀ p, InRange W (24 * n) p → In p) :
    Eventually E.tr (fun st' ↦ SkipFail E k st' ∨
      ∃ (σ' : RtState) (wb : ℕ → BitVec 64),
      st'.pc = Host.addrOf (k + b35Offset) ∧ rspOf st'.data = F ∧ reg st'.data .rax = wb 2 ∧
      reg st'.data .rbx = W ∧
      (∀ r, calleeSaved r = true → r ≠ .rbx → reg st'.data r = reg st.data r) ∧
      st'.data.df = false ∧
      Frame rt σ0 σ' (fun p ↦ V p ∨ scratchRet m0 S p ∨ ∃ c < 3, InRange (wb c) 12800 p)
        (fun _ ↦ False) m0 st'.data ∧
      σ'.live = (wb 2, 12800) :: (wb 1, 12800) :: (wb 0, 12800) :: σ.live ∧
      (∀ c < 3, NewVec σ0 σ' m0 W c (wb c) st'.data.dmem) ∧
      (∀ c < 3, ∀ c' < 3, c ≠ c' → Apart (wb c) 12800 (wb c') 12800) ∧
      WordsAt st'.data.dmem (F - 8#64 + 544#64) 3 (fun t ↦ [1600#64, wb 0, 1600#64].getD t 0) ∧
      WordsAt st'.data.dmem (F - 8#64 + 568#64) 3 (fun t ↦ [1600#64, wb 1, 1600#64].getD t 0) ∧
      ∀ p, InRange (F - 8#64) 33896 p → ¬ InRange (F - 8#64) 8 p →
        ¬ InRange (F - 8#64 + 544#64) 48 p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  have hmalS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgotN : NoWrap (gotAddr "malloc") 8 := (hf.2.2.2.2.2.1.1 _ hmalS).2.1
  have hapG : Apart (F - 8#64) 33896 (gotAddr "malloc") 8 :=
    apart_of_not_inRange hfrN (by decide) (by decide) fun i hi h ↦
      h0.2.2.2.2.2 _ hmalS i hi (hfr _ h)
  have hfrM : ∀ {m : MachineData}, (∀ p, scratchRet m0 S p → (m.dmem.get? p).isSome = true) → Mapped m.dmem (F - 8#64) 33896 :=
    fun hk i hi ↦
    hk _ (hfr _ (inRange_add (by decide) hi))
  -- Windows of the frame, as numbers.
  have hwin : ∀ (o l : Nat) {p : BitVec 64}, o + l ≤ 33896 → 0 < l →
      (InRange (F - 8#64 + BitVec.ofNat 64 o) l p ↔
        (F - 8#64).toNat + o ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + o + l) :=
    fun _ _ {_} hl hl0 ↦ inRange_win (by omega) hl0
  have hfr' : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 :=
    ProverX64V3Clmul.Runtime.inRange_iff hfrN
  have hret' : ∀ {p : BitVec 64}, InRange (F - 8#64) 8 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 8 :=
    ProverX64V3Clmul.Runtime.inRange_iff (by omega)
  -- The return address and a header are in the frame.
  have hhdr : ∀ {o : Nat} {p : BitVec 64}, o + 24 ≤ 33896 →
      InRange (F - 8#64) 8 p ∨ InRange (F - 8#64 + BitVec.ofNat 64 o) 24 p →
        InRange (F - 8#64) 33896 p := fun ho h ↦ by
    rw [hfr']
    rcases h with h | h
    · rw [hret'] at h
      omega
    · rw [hwin _ _ ho (by decide)] at h
      omega
  -- A header's words, kept where its bytes are.
  have hkeepW : ∀ {d d' : DataMem} {o : Nat} {f : ℕ → BitVec 64},
      WordsAt d (F - 8#64 + BitVec.ofNat 64 o) 3 f →
      (∀ p, InRange (F - 8#64 + BitVec.ofNat 64 o) 24 p → d'.get? p = d.get? p) →
      WordsAt d' (F - 8#64 + BitVec.ofNat 64 o) 3 f := fun h hk t ht ↦ (h t ht).of_agree fun i hi ↦
    hk _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add (by decide) (by omega))
  have hfresh : ∀ {σ' : RtState} {c : Nat} {b : BitVec 64} {d : DataMem},
      NewVec σ0 σ' m0 W c b d → ∀ p, InRange b 12800 p → σ0.own p ∨ (m0.dmem.get? p).isNone :=
    fun hv p h ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
      exact hv.fresh i hi
  -- `b7`, `b8`: the length check and the first `malloc`.
  refine (hE.acc.run _ _ (weights_call hp hpc hrsp (hfrM (hf.stk h0)) hfrN hrcx hrunM hrunN hiM hiN hrun hWa hn hn16 hapR hapI
    (hf.2.2.2.2.2.1.1 _ hmalS).1 hgotN hapG (fun p h ↦ hE.stk_in _ p (hfr p h)) (hE.acc.got _ _ hmalS (by decide))
    (fun p h ↦ hE.inp _ p (hrI p h)) fun p h ↦ hE.inp _ p (hiI p h))).bindR fun st1 ⟨hpc1, hret1, hrsp1, hrdi1, hrbx1, hreg1, hk1, hs1, hdf1⟩ ↦ ?_
  have hl1 : Frame rt σ σ (InRange (F - 8#64) 8) (fun _ ↦ False) st.data st1.data :=
    Frame.stack_writes h0 hf hk1 hs1 (fun p h ↦ hfr p (hhdr (o := 0) (by decide) (.inl h)))
      fun _ h ↦ h.elim
  have hf1 : Frame rt σ0 σ (fun p ↦ V p ∨ scratchRet m0 S p) (fun _ ↦ False) m0 st1.data :=
    (hf.trans hl1).mono (fun p h ↦ h.imp_right fun h ↦ hfr p (hhdr (o := 0) (by decide) (.inl h)))
      fun _ h ↦ h.elim id id
  have hWN' : NoWrap W 38400 := by unfold NoWrap at hWN ⊢; omega
  have hW' : ∀ p, InRange W 38400 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ scratchRet m0 S p :=
    fun p hp ↦ hW p (by unfold InRange at hp ⊢; omega)
  have hWI' : ∀ p, InRange W 38400 p → In p := fun p hp ↦ hWI p (by unfold InRange at hp ⊢; omega)
  -- `b9` to `b16`: the first vector.
  refine (alloc_step (k := k) (c := 0) (by decide) (by simp [skipCalls]) (fun _ _ ↦ copy0_goal hp) hE h0 hf1
    (fun p h ↦ h.elim (hV p) .inl) hpc1 hret1 hrsp1 hj hS hrdi1 hrbx1 (.of (by rw [hrsp1, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega) (hdf1.trans hdf)) hfr hfrN
    hWN' hW' hWI').bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ1, b0, hpc2, hrsp2, hrax2, hcs2, hdf2, hf2, hl2, hfp2, hlive2, hv0, -⟩
  · exact .done _ (.inl h2)
  -- `b17`: the first vector's header and the second `malloc`.
  obtain ⟨hx17, hm17, hrdi17, hrsp17, hk17⟩ := i17_out
  refine (hE.acc.run _ _ (hdr_call (o := 544) (b17_in_code.trans hp.1 (by decide)) (hx17 ▸ i17.run)
    (by rw [hm17]; decide) (by rw [hm17]; decide) (by decide) hrdi17 hrsp17 hk17 hpc2 hrsp2 hrax2
    (hfrM (hf2.stk h0)) hfrN (hf2.2.2.2.2.2.1.1 _ hmalS).1 hgotN hapG (fun p h ↦ hE.stk_in _ p (hfr p h)) (hE.acc.got _ _ hmalS (by decide)))).bindR
    fun st3 ⟨hpc3, hret3, hrsp3, hrdi3, hreg3, hh3, hk3, hs3, hdf3⟩ ↦ ?_
  have hl3 := Frame.stack_writes h0 hf2 hk3 hs3 (fun p h ↦ hfr p (hhdr (by decide) h))
    fun _ h ↦ h.elim
  have hf3 : Frame rt σ0 σ1 (fun p ↦ V p ∨ scratchRet m0 S p ∨ InRange b0 12800 p)
      (fun _ ↦ False) m0 st3.data := by
    refine (hf2.trans hl3).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
    rcases h with ((h | h) | h | h) | h
    exacts [.inl h, .inr (.inl h), .inr (.inl h), .inr (.inr h),
      .inr (.inl (hfr p (hhdr (by decide) h)))]
  have hv0' := hv0.of_frame hl3
    (fun i hi h ↦ hv0.not_scratchRet h0 i hi (hfr _ (hhdr (by decide) h))) fun _ _ h ↦ h
  -- `b18` to `b25`: the second vector.
  refine (alloc_step (k := k) (c := 1) (by decide) (by simp [skipCalls]) (fun _ _ ↦ copy1_run hp) hE h0 hf3
    (fun p h ↦ by
      rcases h with h | h | h
      exacts [hV p h, .inl h, .inr (hfresh hv0 p h)])
    hpc3 (hret3.trans (by rw [Nat.add_assoc, b17_next])) hrsp3 hj hS hrdi3
    ((hreg3 .rbx (by decide) (by decide)).trans ((hcs2 .rbx rfl).trans hrbx1))
    (.of_push hal hrsp3 (hdf3.trans hdf2)) hfr hfrN hWN' hW' hWI').bindR fun st4 h4 ↦ ?_
  rcases h4 with h4 | ⟨σ2, b1, hpc4, hrsp4, hrax4, hcs4, hdf4, hf4, hl4, hfp4, hlive4, hv1, hb1⟩
  · exact .done _ (.inl h4)
  have hv0'' := hv0'.of_frame hl4
    (fun i hi h ↦ h.elim (hv0'.not_scratchRet h0 i hi) (hv0'.not_inRange hb1 i hi)) fun _ _ h ↦ h
  -- `b26`: the second vector's header and the third `malloc`.
  obtain ⟨hx26, hm26, hrdi26, hrsp26, hk26⟩ := i26_out
  refine (hE.acc.run _ _ (hdr_call (o := 568) (b26_in_code.trans hp.1 (by decide)) (hx26 ▸ i26.run)
    (by rw [hm26]; decide) (by rw [hm26]; decide) (by decide) hrdi26 hrsp26 hk26 hpc4 hrsp4 hrax4
    (hfrM (hf4.stk h0)) hfrN (hf4.2.2.2.2.2.1.1 _ hmalS).1 hgotN hapG (fun p h ↦ hE.stk_in _ p (hfr p h)) (hE.acc.got _ _ hmalS (by decide)))).bindR
    fun st5 ⟨hpc5, hret5, hrsp5, hrdi5, hreg5, hh5, hk5, hs5, hdf5⟩ ↦ ?_
  have hl5 := Frame.stack_writes h0 hf4 hk5 hs5 (fun p h ↦ hfr p (hhdr (by decide) h))
    fun _ h ↦ h.elim
  have hf5 : Frame rt σ0 σ2
      (fun p ↦ V p ∨ scratchRet m0 S p ∨ InRange b0 12800 p ∨ InRange b1 12800 p)
      (fun _ ↦ False) m0 st5.data := by
    refine (hf4.trans hl5).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
    rcases h with ((h | h | h) | h | h) | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr h)),
      .inr (.inl (hfr p (hhdr (by decide) h)))]
  have hv0₅ := hv0''.of_frame hl5
    (fun i hi h ↦ hv0''.not_scratchRet h0 i hi (hfr _ (hhdr (by decide) h))) fun _ _ h ↦ h
  have hv1' := hv1.of_frame hl5
    (fun i hi h ↦ hv1.not_scratchRet h0 i hi (hfr _ (hhdr (by decide) h))) fun _ _ h ↦ h
  -- `b27` to `b34`: the third vector.
  refine (alloc_step (k := k) (c := 2) (by decide) (by simp [skipCalls]) (fun _ _ ↦ copy2_run hp) hE h0 hf5
    (fun p h ↦ by
      rcases h with h | h | h | h
      exacts [hV p h, .inl h, .inr (hfresh hv0 p h), .inr (hfresh hv1 p h)])
    hpc5 (hret5.trans (by rw [Nat.add_assoc, b26_next])) hrsp5 hj hS hrdi5
    ((hreg5 .rbx (by decide) (by decide)).trans ((hcs4 .rbx rfl).trans
      ((hreg3 .rbx (by decide) (by decide)).trans ((hcs2 .rbx rfl).trans hrbx1))))
    (.of_push hal hrsp5 (hdf5.trans hdf4)) hfr hfrN hWN' hW' hWI').monoR fun st6 h6 ↦ ?_
  rcases h6 with h6 | ⟨σ3, b2, hpc6, hrsp6, hrax6, hcs6, hdf6, hf6, hl6, hfp6, hlive6, hv2, hb2⟩
  · exact .inl h6
  have hv0₆ := hv0₅.of_frame hl6
    (fun i hi h ↦ h.elim (hv0₅.not_scratchRet h0 i hi) (hv0₅.not_inRange hb2 i hi)) fun _ _ h ↦ h
  have hv1₆ := hv1'.of_frame hl6
    (fun i hi h ↦ h.elim (hv1'.not_scratchRet h0 i hi) (hv1'.not_inRange hb2 i hi)) fun _ _ h ↦ h
  -- The three vectors pairwise apart: each later block's bytes were the runtime's or unmapped.
  have a10 : Apart b1 12800 b0 12800 :=
    apart_of_not_inRange hv1.noWrap (by decide) (by decide) (hv0'.not_inRange hb1)
  have a20 : Apart b2 12800 b0 12800 :=
    apart_of_not_inRange hv2.noWrap (by decide) (by decide) (hv0₅.not_inRange hb2)
  have a21 : Apart b2 12800 b1 12800 :=
    apart_of_not_inRange hv2.noWrap (by decide) (by decide) (hv1'.not_inRange hb2)
  -- The frame: the headers in place, the rest unchanged.
  have hcs : ∀ r, calleeSaved r = true → r ≠ .rdi ∧ r ≠ .rsp := fun r hr ↦
    ⟨by rintro rfl; exact absurd hr (by decide), by rintro rfl; exact absurd hr (by decide)⟩
  refine .inr ⟨σ3, fun c ↦ [b0, b1, b2].getD c 0, hpc6, hrsp6, hrax6,
    (hcs6 .rbx rfl).trans ((hreg5 .rbx (by decide) (by decide)).trans ((hcs4 .rbx rfl).trans
      ((hreg3 .rbx (by decide) (by decide)).trans ((hcs2 .rbx rfl).trans hrbx1)))),
    fun r hr hrb ↦ ?_, hdf6, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp hp0 hp1 ↦ ?_⟩
  · rw [hcs6 r hr, hreg5 r (hcs r hr).1 (hcs r hr).2, hcs4 r hr, hreg3 r (hcs r hr).1 (hcs r hr).2,
      hcs2 r hr]
    exact hreg1 r (by rintro rfl; exact absurd hr (by decide)) hrb
      (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
      (hcs r hr).1 (hcs r hr).2
  · refine hf6.mono (fun p h ↦ ?_) fun _ h ↦ h
    rcases h with (h | h | h | h) | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨0, by decide, h⟩), .inr (.inr ⟨1, by decide, h⟩),
      .inr (.inl h), .inr (.inr ⟨2, by decide, h⟩)]
  · rw [hlive6, hlive4, hlive2]
    rfl
  · intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    exacts [hv0₆, hv1₆, hv2]
  · intro c hc c' hc' hne
    unfold Apart at a10 a20 a21
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show c' = 0 ∨ c' = 1 ∨ c' = 2 by omega) with rfl | rfl | rfl <;>
      first | exact absurd rfl hne |
        (simp only [List.getD_cons_zero, List.getD_cons_succ]; unfold Apart; omega)
  · -- The first header, kept by the second vector's run and its header.
    have h0w : ∀ p, InRange (F - 8#64 + BitVec.ofNat 64 544) 24 p → InRange (F - 8#64) 33896 p :=
      fun p h ↦ hhdr (by decide) (.inr h)
    refine hkeepW (hkeepW (hkeepW hh3 fun p h ↦ hfp4 p (h0w p h)) fun p hp ↦ hs5 p ?_)
      fun p h ↦ hfp6 p (h0w p h)
    rw [hwin 544 24 (by decide) (by decide)] at hp
    rintro (h | h)
    · rw [hret'] at h
      omega
    · rw [hwin 568 24 (by decide) (by decide)] at h
      omega
  · exact hkeepW hh5 fun p hp ↦ hfp6 p (hhdr (by decide) (.inr hp))
  · have hn0 : ¬ InRange (F - 8#64 + BitVec.ofNat 64 544) 24 p := fun h ↦ by
      rw [hwin 544 24 (by decide) (by decide)] at h
      rw [hwin 544 48 (by decide) (by decide)] at hp1
      omega
    have hn1 : ¬ InRange (F - 8#64 + BitVec.ofNat 64 568) 24 p := fun h ↦ by
      rw [hwin 568 24 (by decide) (by decide)] at h
      rw [hwin 544 48 (by decide) (by decide)] at hp1
      omega
    rw [hfp6 p hp, hs5 p fun h ↦ h.elim hp0 hn1, hfp4 p hp, hs3 p fun h ↦ h.elim hp0 hn0,
      hfp2 p hp, hs1 p hp0]

end

end ProverX64V3Clmul.KeccakGkr.Skip
