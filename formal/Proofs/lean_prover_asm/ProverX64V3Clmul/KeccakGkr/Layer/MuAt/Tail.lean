module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Sums

/-!
# `mu_at`'s copy and tail; its contract

- `to_tail`: from the sums' end (`AtCopy`), `memcpy(out, &sums, 384)` (`wCopy`, `MemcpySpec`); at
  its return (directive 56) `out` holds the sums (`AtTail`).
- `to_end`: from 56, the registers restored and the tail call `free(buf)` (`wTail`, `free_call`);
  at `free`'s return, `MuAtPost`.
- `muAt_spec`: `MuAtCorrect`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.ProtocolMuAt

@[expose] public section

/-- `out`'s sixteen entries: `F192`s whose values are `mu_at`'s. -/
def OutOk (s : F192) (out : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 16, ∃ e : F192, F192At d (out + BitVec.ofNat 64 (24 * i)) e ∧
    e.toE = ProverAsm.Model.KeccakGkr.Clmul.muAt s.toE i

/-- **After `memcpy`**, directive 56. -/
structure AtTail [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m0 : MachineData) (buf : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  rsp : rspOf st.data = fa m0 8
  df : st.data.df = false
  rbx : reg st.data .rbx = buf
  regs : ∀ r ∈ untouched, reg st.data r = reg m0 r
  mid : Mid rt S σ m0 buf σc st.data
  out : OutOk s (reg m0 .rdi) st.data.dmem

end

public section

/-- A word of a copy's source, at the copy's destination. -/
theorem copy_word {d d' : DataMem} {a src : BitVec 64} {N o : Nat} {v : BitVec 64}
    (hc : BytesAt d' a (NativeRustcX64.bytesOf d src N)) (ho : o + 8 ≤ N)
    (hv : KeccakF.WordAt d (src + BitVec.ofNat 64 o) v) :
    KeccakF.WordAt d' (a + BitVec.ofNat 64 o) v := fun t ht ↦ by
  simp only [List.length_map, List.length_range] at ht
  rw [PolyEval.add_ofNat_add', hc (o + t) (by simp [NativeRustcX64.bytesOf]; omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [← PolyEval.add_ofNat_add', hv t (by simpa using ht)]
  simp

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

/-- A GOT slot's walk environment: the frame and the slot. -/
abbrev gotEnv (m0 d : MachineData) (l : Label) (vars : Nat → BitVec 64 := fun _ ↦ 0)
    (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine d [(base m0, frameBytes), (gotAddr l, 8)] vars ret with roRegions := [1] }

theorem got_wf (P : MuAtPre rt S σ s m0) {l : Label} (hl : l ∈ gotSyms) {d : MachineData}
    (hk : KeptOff σ.own m0.dmem d.dmem) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (gotEnv m0 d l vars ret).WFRo := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  simp only [Tt, muFrame, powersFrame] at hT
  have hl' : l ∈ runtimeSyms := by
    simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  have hfnw : NoWrap (base m0) frameBytes := by
    unfold NoWrap frameBytes muFrame; rw [hb]; omega
  have hgnw : NoWrap (gotAddr l) 8 := (P.got.1 l hl).2.1
  have hap : Apart (base m0) frameBytes (gotAddr l) 8 := by
    refine PolyEval.apart_of_notIn (by decide) (by decide) hfnw fun i hi h ↦ ?_
    exact P.rt.2.2.2.2.2 l hl' i hi (fa_range_scratchRet P (o := 0) (n := frameBytes) (by decide)
      (by rw [fa_zero]; exact h))
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ ?_, hfnw⟩, ⟨fun i hi ↦ hk _ ((P.rt.2.2.2.2.1.1 l hl').2.2 i hi) (GotAt.mapped P.got hl i hi), hgnw⟩,
    trivial⟩ ?_
  · rw [show base m0 + BitVec.ofNat 64 i = fa m0 i from rfl]
    have hs := fa_scratchRet P (o := i) (by unfold frameBytes muFrame at hi; omega)
    exact hk _ (P.rt.2.2.2.1 _ hs) (stack_mapped P hs)
  · intro r r' b b' n n' hro hne h h'
    match r, r', h, h' with
    | 0, 1, h, h' =>
      simp only [Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact hap
    | 1, _, _, _ => simp at hro
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, _ + 2, _, h' => simp at h'
    | _ + 2, _, h, _ => simp at h

/-- A GOT slot's walk state describes the machine, RSP at the frame's `8`. -/
theorem match_got {l : Label} {d : MachineData} (hr : rspOf d = fa m0 8)
    (hg : ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! l).toBitVec i))
    {vars : Nat → BitVec 64} {ret : BitVec 64} {known : List Write}
    (hknown : ∀ w ∈ known, ∀ i < w.n,
      d.dmem.get? ((gotEnv m0 d l vars ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (gotEnv m0 d l vars ret)) i)) :
    Match (gotEnv m0 d l vars ret) (gotS l known) d :=
  { match_ofMachine_ro (m := d) (regions := [(base m0, frameBytes), (gotAddr l, 8)]) (ro := [1])
      (vars := vars) (ret := ret) (sregions := [frameBytes, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label (l ++ "@GOTPCREL"), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show rspOf d = base m0 + BitVec.ofInt 64 ((8 : Nat) : Int)
        rw [hr, BitVec.ofInt_natCast]; rfl, trivial⟩ trivial trivial
      ⟨by
        show (Kraken.Labels.label! (l ++ "@GOTPCREL")).toBitVec = gotAddr l + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, trivial⟩ with
    known := by
      intro w hw i hi
      rcases List.mem_cons.mp hw with rfl | hw
      · show d.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = _
        rw [Nat.zero_add]
        exact hg i hi
      · exact hknown w hw i hi }

/-- The stack at a call from the frame's base. -/
theorem stack_at_base (P : MuAtPre rt S σ s m0) {d : MachineData} (hk : KeptOff σ.own m0.dmem d.dmem)
    (hr : rspOf d = base m0) {n : Nat} (hn : n ≤ S + powersFrame) : StackOk d n := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  simp only [Tt, muFrame, powersFrame] at hT hn
  refine ⟨by rw [hr, hb]; omega, by rw [hr, hb]; omega, fun i hi ↦ ?_⟩
  have hpe : rspOf m0 - BitVec.ofNat 64 (Tt S) + BitVec.ofNat 64 (i + (S + 592 - 432 - n)) =
    rspOf d - BitVec.ofNat 64 n + BitVec.ofNat 64 i := by
      rw [hr]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_of_lt (by rw [toNat_sub_of_le P.T]; simp only [Tt, muFrame, powersFrame]; omega),
        toNat_add_of_lt (by rw [toNat_sub_of_le (by rw [hb]; omega), hb]; omega),
        toNat_sub_of_le P.T, toNat_sub_of_le (by rw [hb]; omega), hb]
      simp only [Tt, muFrame, powersFrame]
      omega
  have hsr : scratchRet m0 (Tt S) (rspOf d - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
    rw [← hpe]; unfold scratchRet
    exact inRange_of_lt (by simp only [Tt, muFrame, powersFrame]; omega)
  exact hk _ (P.rt.2.2.2.1 _ hsr) (stack_mapped P hsr)

omit [Host] in
/-- A scratch stack within a larger one. -/
theorem scratch_mono {d : MachineData} {n n' : Nat} (h : n' ≤ (rspOf d).toNat) (hle : n ≤ n')
    {q : BitVec 64} (hq : scratch d n q) : scratch d n' q := by
  rw [scratch_iff (by omega)] at hq
  rw [scratch_iff h]
  omega

/-- A byte of a callee's scratch stack, from the frame's base, is `Safe`. -/
theorem below_safe (P : MuAtPre rt S σ s m0) {d : MachineData} (hr : rspOf d = base m0)
    {q : BitVec 64} (h : scratch d S q) : Safe S m0 q := by
  have hT := P.T
  have hb := base_toNat P
  simp only [Tt, muFrame, powersFrame] at hT
  rw [scratch_iff (by rw [hr, hb]; omega), hr, hb] at h
  refine .inr (.inr (.inr ⟨?_, by rw [hb]; omega⟩))
  rw [scratch_iff P.T]
  simp only [Tt, muFrame, powersFrame]
  constructor <;> omega

/-- **`memcpy`**: from the sums' end to its return, `out` holding the sums. -/
theorem to_tail (hp : Placed code k) (hcpy : MemcpySpec rt S) (P : MuAtPre rt S σ s m0)
    {buf : BitVec 64} {σc : RtState} {st : MachineState} (A : AtCopy k rt S σ s m0 buf σc st)
    {R : MachineState → Prop}
    (cont : ∀ st', AtTail k rt S σ s m0 buf σc st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  have hkst : KeptOff σ.own m0.dmem st.data.dmem := fun p h ↦ A.mid.fr.1 p fun h' ↦ h'.elim h id
  have hwf := got_wf P (l := "memcpy") (by decide) hkst (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + 56)).toBitVec)
  have hm0 := match_got (m0 := m0) (l := "memcpy") (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + 56)).toBitVec)
    (known := []) A.rsp (A.mid.got "memcpy" (by decide)) (fun w hw ↦ by cases hw)
  refine (walk_df hp wCopy hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; rfl) A.pc hm0).bind fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1, hret1⟩ := hh
  obtain ⟨hmem1, hrsp1', hrdi1', hrsi1', hrdx1', hrbx1'⟩ := copy_ok
  have hb0 : (gotEnv m0 st.data "memcpy" (fun _ ↦ 0) (Host.addrOf (k + 56)).toBitVec).regions[0]? =
      some (base m0, frameBytes) := rfl
  -- The walk writes the return slot only.
  have hw1 : ∀ p, Written (gotEnv m0 st.data "memcpy" (fun _ ↦ 0) (Host.addrOf (k + 56)).toBitVec)
      wCopy.S0 p → InRange (fa m0 0) 8 p := fun p ⟨w, hw, b', sz, hbs, h1, h2⟩ ↦ by
    rw [hmem1, List.mem_singleton] at hw
    subst hw
    rw [hb0] at hbs
    simp only [Option.some.injEq, Prod.mk.injEq] at hbs
    obtain ⟨rfl, rfl⟩ := hbs
    rw [fa_zero, inRange_iff (by rw [hb]; simp only [Tt, muFrame, powersFrame] at hT; omega)]
    dsimp only at h1 h2
    omega
  have hso1 := (hm1.sameOutside_ro hwf).mono hw1
  have hk1 := hm1.kept_ro hwf
  have M1 := A.mid.keep P hk1 hso1 fun _ h ↦ .inr (.inl h)
  have hrsp1 : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hrsp1']
    show base m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi1').trans A.r14
  have hrsi1 : reg st1.data .rsi = fa m0 32 := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi1']
    show base m0 + BitVec.ofInt 64 ((32 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]; rfl
  have hrdx1 : (reg st1.data .rdx).toNat = 384 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx1']; rfl
  have hk01 : KeptOff σ.own m0.dmem st1.data.dmem := fun p ho h ↦ hk1 p (hkst p ho h)
  have hst := stack_at_base P hk01 hrsp1 (n := S) (by omega)
  have hdata : rt.DataOk (CopyMem S st1.data) st1.data.dmem := by
    refine Runtime.DataOk.of_inv M1.fr.2.1 fun p hp ho ↦ ?_
    have hown := M1.fr.2.2.2.2.1 p ho
    rcases hp with hq | hs
    · rw [hrdi1, hrdx1] at hq
      rcases hown with h | h | h
      · rw [inRange_eq hq] at h; exact P.out.2.2.2 _ hq h
      · exact not_isNone_of_isSome (Mapped.of_inRange P.out.1 hq) h
      · exact h
    · have hsc : scratchRet m0 (Tt S) p := by
        rw [scratchRet_iff hst.1 hst.2.1] at hs
        rw [scratchRet_iff P.T P.top]
        simp only [Tt, muFrame, powersFrame] at hT ⊢
        rw [hrsp1, hb] at hs
        omega
      rcases hown with h | h | h
      · exact P.rt.2.2.2.1 _ hsc h
      · exact not_isNone_of_isSome (stack_mapped P hsc) h
      · exact h
  have hdr : DataRule rt (CopyMem S st1.data) st1.data :=
    ⟨⟨by rw [hrsp1, hb]; have := P.rsp16; simp only [Tt, muFrame, powersFrame] at hT ⊢; omega,
      hdf1.trans A.df⟩, hdata⟩
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data S ∧ DataRule rt (CopyMem S st1.data) st1.data := by
    refine ⟨⟨stack_at_base P hk01 hrsp1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst,
      hdr⟩ <;> simp only [hrdi1, hrsi1, hrdx1]
    · exact fun i hi ↦ hk01 _ (P.out.2.2.2 i hi) (P.out.1 i hi)
    · exact fun i hi ↦ by
        have hs : scratchRet m0 (Tt S) (fa m0 32 + BitVec.ofNat 64 i) := by
          rw [fa_add]; exact fa_scratchRet P (by omega)
        exact hk01 _ (P.rt.2.2.2.1 _ hs) (stack_mapped P hs)
    · exact P.out.2.1
    · unfold NoWrap; rw [fa_toNat P (by omega)]; simp only [Tt, muFrame, powersFrame] at hT; omega
    · have := area_apart_fa P P.out (o := 32) (len := 384) (by decide) (by decide)
      unfold Apart at this ⊢; omega
    · have := area_apart_fa P P.out (o := 0) (len := 8) (by decide) (by decide)
      rw [fa_zero, ← hrsp1] at this
      unfold Apart at this ⊢; omega
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hret1 hpre hrsp1 hrdi1 hrsi1 hrdx1 hm1 hso1 hk1 M1 hk01 hst hdf1
  have hpc1' : pc1 = Kraken.Labels.label! "memcpy" := hpc1
  refine Eventually.bind (Spec.apply hcpy hpc1' hpre) fun st2 ⟨hpc2, hrsp2, ⟨⟨dd, hpost, hsd⟩, hk2⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hcopy, hsod, hsv⟩ := hpost
  simp only at hcopy hsod hsv
  have hso2 : SameOutside d1.dmem st2.data.dmem
      (fun p ↦ InRange (reg d1 .rdi) 384 p ∨ scratch d1 S p) := fun p hp ↦
    (hsd p fun h ↦ hp (.inr h)).trans (hsod p fun h ↦ hp (.inl (by rw [hrdx1] at h; exact h)))
  have M2 := M1.keep P hk2 hso2 fun p h ↦ h.elim (fun h ↦ .inr (.inr (.inl (by rw [hrdi1] at h; exact h))))
    (below_safe P hrsp1)
  refine cont st2 ⟨hpc2.trans hret1, ?_, hdf2, ?_, fun r hr ↦ ?_, M2, ?_⟩
  · rw [hrsp2, hrsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; rfl
  · rw [show reg st2.data .rbx = reg d1 .rbx from hsv.1 .rbx rfl,
      show reg d1 .rbx = _ from hm1.regs .rbx _ hrbx1']
    exact A.rbx
  · rw [show reg st2.data r = reg d1 r from hsv.1 r (untouched_saved r hr),
      show reg d1 r = _ from hm1.regs r _ (keep_ok r hr).2.2.1]
    exact A.regs r hr
  · obtain ⟨vals, hwords, hvals⟩ := A.sums
    intro i hi
    refine ⟨⟨vals i 0, vals i 1, vals i 2⟩, ?_, hvals i hi⟩
    have hw : ∀ j < 3, KeccakF.WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 (24 * i + 8 * j))
        (vals i j) := by
      intro j hj
      have h1 : KeccakF.WordAt d1.dmem (fa m0 32 + BitVec.ofNat 64 (24 * i + 8 * j)) (vals i j) := by
        rw [fa_add, ← Nat.add_assoc]
        exact bytes_same (hwords i hi j hj) fun t ht ↦ hso1 _ fun h ↦ by
          simp only [List.length_map, List.length_range] at ht
          rw [fa_add] at h
          have hT' := hT
          simp only [Tt, muFrame, powersFrame] at hT'
          rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P (by omega),
            fa_toNat P (by omega)] at h
          omega
      rw [hrsi1, hrdx1, hrdi1] at hcopy
      have h2 := copy_word (N := 384) (o := 24 * i + 8 * j) hcopy (by omega) h1
      exact bytes_same h2 fun t ht ↦ hsd _ fun h ↦ by
        simp only [List.length_map, List.length_range] at ht
        rw [PolyEval.add_ofNat_add'] at h
        have hT' := hT
        simp only [Tt, muFrame, powersFrame] at hT'
        exact area_not_stack P P.out (inRange_of_lt (n := 384) (i := 24 * i + 8 * j + t) (by omega))
          (scr (below_scratch P hrsp1 (scratch_mono (n := S) (n' := S + powersFrame) (by
            rw [hrsp1, hb]; simp only [powersFrame]; omega) (by simp only [powersFrame]; omega) h)))
    have h0 := hw 0 (by decide)
    have h1 := hw 1 (by decide)
    have h2 := hw 2 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [← PolyEval.add_ofNat_add'] at h1 h2
    exact ⟨h0, h1, h2⟩

/-- The tail walk's variables: the pushed RBX and R14. -/
def tailVars (m0 : MachineData) (i : Nat) : BitVec 64 := if i = 0 then reg m0 .rbx else reg m0 .r14

omit [Host] in
theorem frame_top : fa m0 432 = rspOf m0 := by
  rw [fa, base, show muFrame = 432 from rfl, BitVec.sub_add_cancel]

/-- **The tail**: the registers restored, `free(buf)` by a tail call, and the return with
`MuAtPost`. -/
theorem to_end (hp : Placed code k) (hfree : FreeSpec rt S) (P : MuAtPre rt S σ s m0)
    {buf : BitVec 64} {σc : RtState} {st : MachineState} (A : AtTail k rt S σ s m0 buf σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      MuAtPost rt S σ s m0 st'.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st') st := by
  have hT := P.T
  have htop := P.top
  have hb := base_toNat P
  have M := A.mid
  have hkst : KeptOff σ.own m0.dmem st.data.dmem := fun p h ↦ M.fr.1 p fun h' ↦ h'.elim h id
  have hwf := got_wf P (l := "free") (by decide) hkst (vars := tailVars m0) (ret := 0)
  have hm0 := match_got (m0 := m0) (l := "free") (vars := tailVars m0) (ret := 0)
    (known := [⟨0, 8, 8, .lit 24⟩, ⟨0, 416, 8, .var 0⟩, ⟨0, 424, 8, .var 1⟩]) A.rsp
    (M.got "free" (by decide)) fun w hw i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · have := M.w8 i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        show st.data.dmem.get? (base m0 + BitVec.ofNat 64 (8 + i)) = some (byteOf (BitVec.ofNat 64 24) i)
        rw [← PolyEval.add_ofNat_add']
        exact this
      · have := M.w416 i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        show st.data.dmem.get? (base m0 + BitVec.ofNat 64 (416 + i)) = some (byteOf (tailVars m0 0) i)
        simp only [tailVars, ↓reduceIte]
        rw [← PolyEval.add_ofNat_add']
        exact this
      · have := M.w424 i (by simpa using hi)
        simp only [List.getElem_map, List.getElem_range] at this
        show st.data.dmem.get? (base m0 + BitVec.ofNat 64 (424 + i)) = some (byteOf (tailVars m0 1) i)
        simp only [tailVars, Nat.one_ne_zero, ↓reduceIte]
        rw [← PolyEval.add_ofNat_add']
        exact this
  refine (walk_df hp wTail hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) A.pc hm0).bind fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  obtain ⟨hmem1, hrsp1', hrdi1', hrbx1', hr141'⟩ := tail_ok
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem1
  have hrsp1 : rspOf st1.data = rspOf m0 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hrsp1']
    show base m0 + BitVec.ofInt 64 ((muFrame : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]; exact frame_top
  have hrdi1 : reg st1.data .rdi = buf := (hm1.regs .rdi _ hrdi1').trans A.rbx
  have hf1 : Frame rt σ σc (Wr S σ m0) (fun _ ↦ False) m0 st1.data := by
    have := M.fr; unfold Frame at this ⊢; rw [hd1]; exact this
  have hpre : RtPre rt S σc st1.data :=
    RtPre.of_frame P.rt hf1 hrsp1 (by omega) fun _ h ↦ h.elim
  have hlive : (reg st1.data .rdi, 576) ∈ σc.live := by
    rw [hrdi1, M.live]; exact List.mem_cons_self
  have hoff : ∀ i < 576, ¬ scratchRet st1.data S (reg st1.data .rdi + BitVec.ofNat 64 i) := fun i hi h ↦ by
    rw [hrdi1] at h
    have hsc : scratchRet m0 (Tt S) (buf + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff hpre.1.1 hpre.1.2.1, hrsp1] at h
      rw [scratchRet_iff P.T P.top]
      simp only [Tt, muFrame, powersFrame] at hT ⊢
      omega
    rcases M.fresh i hi with h1 | h1
    · exact P.rt.2.2.2.1 _ hsc h1
    · exact not_isNone_of_isSome (stack_mapped P hsc) h1
  refine free_call_off (n := 576) hfree hpc1 hpre ⟨by rw [hrsp1]; exact P.rsp16, hdf1.trans A.df⟩ hlive hoff
    fun st2 σ' hpc2 hrsp2 hsv2 hdf2 hf2 hl2 _ ↦ .done _ (.inl ?_)
  rw [hrdi1] at hf2 hl2
  have hret : retOf st1.data = retOf m0 :=
    ProverX64V3Clmul.Runtime.retOf_congr hrsp1 fun j hj ↦ by rw [hd1]; exact M.ret j hj
  -- A byte of `free`'s scratch stack is on the entry's.
  have hscr : ∀ {q}, scratch st1.data S q → scratch m0 (Tt S) q := fun h ↦ by
    rw [scratch_iff (by rw [hrsp1]; simp only [Tt] at hT; omega), hrsp1] at h
    rw [scratch_iff P.T]
    simp only [Tt] at hT ⊢
    omega
  -- The buffer was `Fresh`.
  have hbuf : ∀ {q}, InRange buf 576 q → Fresh σ m0 q := fun h ↦ by
    rw [inRange_eq h]; exact M.fresh _ h
  refine ⟨hpc2.trans hret, by rw [hrsp2, hrsp1], ⟨fun r hr ↦ ?_, fun p ho h ↦ hf2.1 p (fun h' ↦ h'.elim
      (fun hc ↦ (M.fr.2.2.2.2.1 p hc).elim ho fun h1 ↦ h1.elim (fun hn ↦ not_isNone_of_isSome h hn) False.elim)
      (fun hq ↦ (hbuf hq).elim ho fun hn ↦ not_isNone_of_isSome h hn)) (hd1 ▸ hkst p ho h)⟩,
    hdf2, σ', ?_, ?_, ?_⟩
  · rw [hsv2 r hr]
    have hun : ∀ r ∈ untouched, reg st1.data r = reg m0 r := fun r hr ↦
      (hm1.regs r _ ((keep_ok r (by simpa [untouched] using hr)).2.2.2)).trans (A.regs r hr)
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm1.regs .rbx _ hrbx1').trans rfl
    · exact hun .rbp (by simp [untouched])
    · exact hun .r12 (by simp [untouched])
    · exact hun .r13 (by simp [untouched])
    · exact (hm1.regs .r14 _ hr141').trans rfl
    · exact hun .r15 (by simp [untouched])
  · intro i hi
    obtain ⟨e, he, hv⟩ := A.out i hi
    refine ⟨e, PolyEval.F192At.of_same (X := fun q ↦ ¬ (σc.own q ∨ scratch st1.data S q ∨
        InRange buf 576 q ∨ (st1.data.dmem.get? q).isNone) → False) (fun q hq ↦ ?_)
      (by rw [← hd1] at he; exact he) fun t ht h ↦ ?_, hv⟩
    · exact hf2.2.2.2.1 q fun h ↦ hq fun h' ↦ h' h
    · apply h
      have hq : InRange (reg m0 .rdi) 384 (reg m0 .rdi + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 t) := by
        rw [PolyEval.add_ofNat_add']; exact inRange_of_lt (by omega)
      have hnf := area_not_fresh P.out hq
      rintro (h1 | h1 | h1 | h1)
      · exact hnf (own_fresh' hf1 h1)
      · exact area_not_stack P P.out hq (scr (hscr h1))
      · exact hnf (hbuf h1)
      · rw [hd1] at h1
        exact not_isNone_of_isSome (hkst _ (by rw [inRange_eq hq]; exact P.out.2.2.2 _ hq) (Mapped.of_inRange P.out.1 hq)) h1
  · have hf := (hf1.trans hf2).mono (W' := fun p ↦ (scratch m0 (Tt S) p ∨ InRange (reg m0 .rdi) 384 p) ∨
        Fresh σ m0 p) (G' := fun p ↦ Fresh σ m0 p)
      (fun p h ↦ h.elim id fun h ↦ .inl (.inl (hscr h))) (fun p h ↦ h.elim False.elim hbuf)
    exact Frame.drop_w (Frame.drop_g hf fun _ h ↦ h) fun _ h ↦ h
  · rw [hl2, M.live, List.erase_cons_head]

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
