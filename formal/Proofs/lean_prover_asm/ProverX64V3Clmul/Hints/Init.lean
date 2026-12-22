module

public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0

/-!
# `OnceLock<(GPow, F64)>::initialize` for `bounded_dlog`'s table (x86-64)

The outer `initialize` of `bounded_dlog::TABLE`, ingested as `ProverX64V3Clmul.Execute.HintsGPowClosure0`:

- `b0`: the test of `TABLE`'s `Once` word (at `656`); `b1`: `ret` when it is `0` (complete);
- `b2`: otherwise, 40 bytes of locals: `slot` (at `B + 32`, `B` the frame's base 48 below the entry's
  RSP) holds `TABLE`'s address, the closure's data (at `B + 24`) points to `slot`, then
  `Once::call(&word, &data, &vtable)`;
- `b3`: the locals released, `ret`.

`table_init_spec` proves `TableInitSpec` from `Once::call`'s contract (`OnceCallSpec`) and the
closure's (`TableClosureSpec`): with the word `3` the closure builds the table at `TABLE` and
`Once::call` sets the word to `0`.
-/

namespace ProverX64V3Clmul.Hints.Init

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.HintsGPowClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

@[expose] public section

/-- The regions: the 40 bytes of locals and the return slot of `Once::call` below the entry's
return address, and that (`56` bytes from `B`); `TABLE`. -/
def regsOf [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBelow m0 48, 56), (addrOf tableLabel, tableBytes)]

/-- The environment at the entry `m0`, the call's return address `ret`. -/
abbrev env0 [Kraken.Labels] (m0 : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m0 (regsOf m0) (fun _ ↦ 0) ret

/-- The state at entry: RSP 48 above the frame's base, `TABLE` region 1. -/
def eS : SState := init [56, 664] [(.rsp, .ptr 0 48)] [] [] [(.label tableLabel, 1, 0)]

/-- The state after `Once::call`: RSP 8 above the frame's base. -/
def rS : SState := init [56, 664] [(.rsp, .ptr 0 8)]

/-- The test of the `Once` word. -/
def wordNe : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 656 4) (.load 1 656 4)) (.lit 0))

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 q0.out
sym_part q3 := exec b3 rS

public section

theorem q0_exit : q0.exit = .cond wordNe label_1 := by decide +kernel
theorem q0_mem : q0.out.mem = [] := by decide +kernel
theorem q0_keeps : keeps eS q0.out = true := by decide +kernel
theorem q0_rsp : q0.out.reg .rsp = some (.ptr 0 48) := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_keeps : keeps eS q1.out = true := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem q2_exit : q2.exit = .call ProverAsm.Runtime.onceCallLabel := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 24, 8, .ptr 0 32⟩, ⟨0, 40, 8, .ptr 0 23⟩,
    ⟨0, 32, 8, .label tableLabel⟩] := by decide +kernel
theorem q2_keeps : keeps eS q2.out = true := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧
    q2.out.reg .rdi = some (.bin .add .W64 (.label tableLabel) (.lit 656)) ∧
    q2.out.reg .rsi = some (.ptr 0 24) ∧ q2.out.reg .rdx = some (.label vtableLabel) := by
  decide +kernel

theorem q3_exit : q3.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_keeps : keeps rS q3.out = true := by decide +kernel
theorem q3_rsp : q3.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b2Offset := by decide +kernel

end

/-! ## Addresses -/

public section

theorem inR {a p : BitVec 64} {A n : Nat} (ha : a.toNat = A) (h : A + n ≤ 2 ^ 64) :
    InRange a n p ↔ A ≤ p.toNat ∧ p.toNat < A + n := inRange_num ha h

/-- A word's 4 bytes, little-endian. -/
theorem bytes4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) :
    BytesAt d a ((List.range 4).map fun i ↦ UInt8.ofNat (v / 256 ^ i)) := fun i hi ↦ by
  simp only [List.length_map, List.length_range] at hi
  rw [get?_of_wordAt h hi]
  simp

theorem wordNe_eval [Kraken.Labels] {env : Env} {v : Nat}
    (h : BytesAt env.mem0 (env.base 1 + BitVec.ofNat 64 656)
      ((List.range 4).map fun i ↦ UInt8.ofNat (v / 256 ^ i))) (hv : v = 0 ∨ v = 3) :
    wordNe.eval env = decide (v ≠ 0) := by
  have hl := Env.load_of_bytesAt (env := env) (r := 1) (off := 656) (n := 4) (by simp) h
  simp only [wordNe, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, hl]
  rcases hv with rfl | rfl <;> decide

end

theorem nw656 {t : Nat} (h : t + 664 ≤ 18446744073709551616) : t + (giantOff + 8) ≤ 2 ^ 64 := by
  simp only [giantOff]; omega

/-! ## The proof -/

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat}

/-- **`OnceLock::initialize` meets `TableInitSpec`**, from `Once::call`'s contract and the closure's,
at the stack budget the closure and `Once::call` take. -/
theorem table_init_spec (hp : Placed code k) (hdk : DfKept)
    (honce : OnceCallSpec rt (Sc + closureFrame)) (hcl : TableClosureSpec rt Sc) :
    TableInitSpec rt (Sc + closureFrame + onceFrame) := by
  rintro σ tb m0 ⟨hrt, hdf, h16, hcs, htab, hoff, hvt, hvoff, hct⟩
  set S := Sc + closureFrame + onceFrame with hSdef
  have hS : S = Sc + 1488 := rfl
  have hT : S + 48 ≤ (rspOf m0).toNat := hrt.1.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  set r0 := (rspOf m0).toNat with hr0
  set B := stackBelow m0 48 with hBdef
  have hB : B.toNat = r0 - 48 := stackBelow_toNat (by omega)
  set T := addrOf tableLabel with hTdef
  obtain ⟨hTmap, hTnw, hTown, hTgot, htw⟩ := htab
  rw [← hTdef] at hTmap hTnw hTown hTgot
  have hTap : Apart T tableBytes (rspOf m0 - BitVec.ofNat 64 (S + 48)) (S + 48 + 8) := hoff
  have hstk : (rspOf m0 - BitVec.ofNat 64 (S + 48)).toNat = r0 - (S + 48) :=
    KeccakGkr.toNat_sub_of_le hT
  unfold Apart at hTap
  rw [hstk] at hTap
  unfold NoWrap at hTnw
  obtain ⟨t, ht⟩ : ∃ t, T.toNat = t := ⟨_, rfl⟩
  have hTap' : t + 664 ≤ r0 - (S + 48) ∨ r0 + 8 ≤ t := by
    rw [ht] at hTap; simp only [tableBytes] at hTap; omega
  have hTnw' : t + 664 ≤ 18446744073709551616 := by rw [← ht]; exact hTnw
  -- The environment at the entry: the frame and `TABLE`.
  set retv := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hwf : (env0 m0 retv).WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ ?_, ?_⟩, ⟨hTmap, hTnw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · have := hrt.1.2.2 (S + i) (by show S + i < S + 48 + 8; omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 (S + 48) + BitVec.ofNat 64 (S + i) =
        stackBelow m0 48 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
          rw [KeccakGkr.toNat_add_of_lt (by rw [hstk]; omega), hstk,
            KeccakGkr.toNat_add_of_lt (by rw [← hBdef, hB]; omega), ← hBdef, hB]
          omega)] at this
    · show B.toNat + 56 ≤ 2 ^ 64; omega
    · rw [List.mem_singleton] at he; subst he
      show B.toNat + 56 ≤ T.toNat ∨ T.toNat + 664 ≤ B.toNat
      simp only [tableBytes] at hTap; omega
  have hm0 : Match (env0 m0 retv) eS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf m0 = stackBelow m0 48 + BitVec.ofInt 64 48
      unfold stackBelow
      rw [show BitVec.ofInt 64 48 = 48#64 by decide]
      bv_omega
    · show (Kraken.label! tableLabel).toBitVec = T + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; rfl
  -- `b0`: the test of the word.
  have hentry : Kraken.label! tableInitLabel = Host.addrOf (k + b0Offset) := by
    rw [show tableInitLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  rw [hentry]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (env0 m0 retv) q0.out st.data ∧
      PcOk (env0 m0 retv) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk] at hpc1
  have hwb : ∀ v, WordAt m0.dmem (T + BitVec.ofNat 64 onceOff) 4 v → (v = 0 ∨ v = 3) →
      wordNe.eval (env0 m0 retv) = decide (v ≠ 0) := fun v hv hv' ↦
    wordNe_eval (bytes4 hv) hv'
  cases tb with
  | some h =>
    -- The table is built: `ret`.
    obtain ⟨hw0, hbuilt⟩ := htw
    rw [hwb 0 hw0 (.inl rfl)] at hpc1
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st ↦ Match (env0 m0 retv) q1.out st.data ∧
        PcOk (env0 m0 retv) q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ (.inl ?_)
    rw [q1_exit] at hpc2
    simp only [PcOk] at hpc2
    have hd2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf q1_mem
    have hsv : Saved m0 st2.data := hm0.saved hm2 hwf rfl q1_keeps
    refine ⟨?_, ?_, ?_, σ, h, ?_, ?_, fun _ ↦ rfl, ?_, fun b hb ↦ ?_⟩
    · rw [hpc2]
      exact load_ret (F := 48) (rest := [(T, tableBytes)])
        (StackOk.mono hrt.1 (by simp only [initFrame]; omega)) fun _ _ ↦ rfl
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ q1_rsp]
      exact frame_rsp (m := m0) (rest := [(T, tableBytes)]) 48 8
    · rw [hdf2, hdf1]; exact hdf
    · exact RtPost.of_frame hsv.1 ((Frame.refl hrt).congr hd2) (W := fun _ ↦ False)
        (fun _ h ↦ h.elim)
    · rw [hd2]; exact ⟨hTmap, hTnw, hTown, hTgot, hw0, hbuilt⟩
    · intro b; simp [tableNew]
    · simp [tableNew] at hb
  | none =>
    rw [hwb 3 htw (.inr rfl)] at hpc1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, ↓reduceIte] at hpc1
    rw [hp.label label_1_at, label_1_eq] at hpc1
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st ↦ Match (env0 m0 retv) q2.out st.data ∧
        PcOk (env0 m0 retv) q2.exit (Host.addrOf (k + b2Offset + b2.length)) st) hk2 q2.run hwf
      (fun _ _ ↦ rfl) hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    rw [q2_exit] at hpc2
    simp only [PcOk] at hpc2
    obtain ⟨hrsp2, hrdi2, hrsi2, hrdx2⟩ := q2_regs
    have hb0 : (env0 m0 retv).regions[0]? = some (B, 56) := rfl
    -- Numbers: the entry's stack, `TABLE`, the slot.
    have hTr : ∀ p, InRange T tableBytes p → p.toNat < r0 - (S + 48) ∨ r0 + 8 ≤ p.toNat :=
      fun p hp ↦ by rw [inR rfl hTnw] at hp; simp only [tableBytes] at *; omega
    have hsr : ∀ p, scratchRet m0 (S + 48) p ↔ r0 - (S + 48) ≤ p.toNat ∧ p.toNat < r0 + 8 :=
      fun p ↦ KeccakGkr.scratchRet_iff hT htop
    have hsmap : ∀ p, scratchRet m0 (S + 48) p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
      have := hrt.1.2.2 (p.toNat - (r0 - (S + 48))) (by rw [hsr] at hp; show _ < S + 48 + 8; omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 (S + 48) + BitVec.ofNat 64 (p.toNat - (r0 - (S + 48))) = p
        from BitVec.eq_of_toNat_eq (by
          rw [KeccakGkr.toNat_add_of_lt (by rw [hstk]; rw [hsr] at hp; omega), hstk]
          rw [hsr] at hp; omega)] at this
    have hsown : ∀ p, scratchRet m0 (S + 48) p → ¬ σ.own p := fun p hp ↦ hrt.2.2.2.1 p hp
    have hTown' : ∀ p, InRange T tableBytes p → ¬ σ.own p := fun p hp ↦
      hTown p ⟨_, List.mem_singleton_self _, hp⟩
    have hTmap' : ∀ p, InRange T tableBytes p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
      have e : p = T + BitVec.ofNat 64 (p - T).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]; exact hTmap _ hp
    -- The registers at `Once::call`'s entry.
    have e_rsp : rspOf st2.data = B := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ hrsp2]
      show B + BitVec.ofInt 64 0 = B
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    have e_rdi : reg st2.data .rdi = T + BitVec.ofNat 64 onceOff := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ hrdi2]; rfl
    have e_rsi : reg st2.data .rsi = B + 24#64 := by
      show st2.data.regs.get64 .rsi = _
      rw [hm2.regs .rsi _ hrsi2]
      show B + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = 24#64 by decide]
    have e_rdx : reg st2.data .rdx = addrOf vtableLabel := by
      show st2.data.regs.get64 .rdx = _
      rw [hm2.regs .rdx _ hrdx2]; rfl
    -- Memory at `Once::call`'s entry: the frame written.
    have hk02 : Kept m0.dmem st2.data.dmem := hm2.kept hwf
    have hs02 : SameOutside m0.dmem st2.data.dmem (InRange B 48) := by
      intro q hq
      refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      rw [q2_mem] at hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by rcases hw' with rfl | rfl | rfl | rfl <;> simp
      rw [hwr.1, hb0] at hbs
      cases hbs
      rw [inR hB (by omega)]
      omega
    have hB48 : ∀ p, InRange B 48 p → scratchRet m0 (S + 48) p := fun p hp ↦ by
      rw [inR hB (by omega)] at hp; rw [hsr]; omega
    have hdata : WordAt st2.data.dmem (B + 24#64) 8 (B + 32#64).toNat := by
      have := hm2.bytesAt_write hb0 (o := 24) (n := 8) (by decide) (v := .ptr 0 32)
        (by rw [q2_mem]; decide)
      refine wordAt_of_kword ?_
      have e : (Sym.ptr 0 32).eval (env0 m0 retv) = B + 32#64 := by
        show B + BitVec.ofInt 64 32 = _; rw [show BitVec.ofInt 64 32 = 32#64 by decide]
      rw [e] at this
      exact this
    have hslotw : WordAt st2.data.dmem (B + 32#64) 8 T.toNat := by
      have := hm2.bytesAt_write hb0 (o := 32) (n := 8) (by decide) (v := .label tableLabel)
        (by rw [q2_mem]; decide)
      exact wordAt_of_kword this
    set slot := B + 32#64 with hslotdef
    have hslotN : slot.toNat = r0 - 16 := by
      rw [hslotdef, KeccakGkr.toNat_add_of_lt (by rw [hB]; omega), hB]; omega
    have hslotR : ∀ p, InRange slot 8 p → scratchRet m0 (S + 48) p := fun p hp ↦ by
      rw [inR hslotN (by omega)] at hp; rw [hsr]; omega
    have hdataN : (B + 24#64).toNat = r0 - 24 := by
      rw [KeccakGkr.toNat_add_of_lt (by rw [hB]; omega), hB]; omega
    -- The constants: off the entry's stack and `TABLE`.
    have hconst : ∀ p, ConstByte p → ¬ scratchRet m0 (S + 48) p ∧ ¬ InRange T tableBytes p := by
      obtain ⟨hl, -, hfa⟩ := hcs
      have hoffT := hct
      intro p hp
      rcases hp with ⟨l, hlm, hin⟩ | hin
      · obtain ⟨-, -, hnw, hap, -⟩ := hl l hlm
        have hapT := hoffT.1 l hlm
        unfold Apart NoWrap at *
        rw [KeccakGkr.toNat_sub_of_le (by simp only [initFrame]; omega)] at hap
        rw [inR rfl hnw] at hin
        rw [hsr, inR rfl hTnw]
        rw [← hTdef] at hapT
        rw [← hr0] at hap
        simp only [initFrame, tableBytes] at *
        omega
      · obtain ⟨hnw, hap, -⟩ := hfa
        have hapT := hoffT.2
        unfold Apart NoWrap at *
        rw [KeccakGkr.toNat_sub_of_le (by simp only [initFrame]; omega)] at hap
        rw [inR rfl hnw] at hin
        rw [hsr, inR rfl hTnw]
        rw [← hTdef] at hapT
        rw [← hr0] at hap
        simp only [initFrame, tableBytes] at *
        omega
    -- The closure's precondition at its entry `m1`, from `Once::call`'s callback.
    have hword : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p → InRange T tableBytes p :=
      fun p hp ↦ inRange_sub (o := onceOff) (by decide) hp
    have hpre1 : ∀ m1, OnceCallback rt (Sc + closureFrame) σ st2.data m1 →
        TableClosurePre rt Sc σ slot m1 := by
      rintro m1 ⟨⟨j, hj, hrsp1⟩, h16', hrdi1, hdf1', hk21, hs21, hrt1⟩
      simp only [onceFrame] at hj
      have hof : onceFrame = 112 := rfl
      have hr1 : (rspOf m1).toNat = r0 - 48 - j := by
        rw [hrsp1, e_rsp, KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
      have hag21 : ∀ p, r0 - 48 ≤ p.toNat → p.toNat < r0 + 8 →
          m1.dmem.get? p = st2.data.dmem.get? p := fun p h1 h2 ↦ hs21 p fun h ↦ by
        rcases h with h | h
        · unfold onceFrameAt at h
          rw [e_rsp, inR (KeccakGkr.toNat_sub_of_le (by rw [hB]; simp only [onceFrame]; omega))
            (by rw [hB]; simp only [onceFrame]; omega), hB] at h
          simp only [onceFrame] at h
          omega
        · rw [e_rdi] at h
          rcases hTr p (hword p h) with h' | h' <;> omega
      have honceR : ∀ p, onceFrameAt st2.data p → scratchRet m0 (S + 48) p := fun p hp ↦ by
        unfold onceFrameAt at hp
        rw [e_rsp, inR (KeccakGkr.toNat_sub_of_le (by rw [hB]; simp only [onceFrame]; omega))
          (by rw [hB]; simp only [onceFrame]; omega), hB] at hp
        rw [hsr]; simp only [onceFrame] at hp; omega
      have hag01 : ∀ p, ¬ scratchRet m0 (S + 48) p → ¬ InRange T tableBytes p →
          m1.dmem.get? p = m0.dmem.get? p := fun p h1 h2 ↦
        (hs21 p fun h ↦ h.elim (fun h ↦ h1 (honceR p h))
          fun h ↦ h2 (hword p (by rw [e_rdi] at h; exact h))).trans (hs02 p fun h ↦ h1 (hB48 p h))
      have hwd1 : WordAt m1.dmem (B + 24#64) 8 slot.toNat :=
        hdata.of_agree fun i hi ↦ hag21 _
          (by rw [KeccakGkr.toNat_add_of_lt (by rw [hdataN]; omega), hdataN]; omega)
          (by rw [KeccakGkr.toNat_add_of_lt (by rw [hdataN]; omega), hdataN]; omega)
      have hws1 : WordAt m1.dmem slot 8 T.toNat :=
        hslotw.of_agree fun i hi ↦ hag21 _
          (by rw [KeccakGkr.toNat_add_of_lt (by rw [hslotN]; omega), hslotN]; omega)
          (by rw [KeccakGkr.toNat_add_of_lt (by rw [hslotN]; omega), hslotN]; omega)
      have hstk1 : (rspOf m1 - BitVec.ofNat 64 (Sc + closureFrame)).toNat =
          r0 - 48 - j - (Sc + closureFrame) :=
        by rw [KeccakGkr.toNat_sub_of_le (by rw [hr1]; simp only [closureFrame]; omega), hr1]
      have hTn : T.toNat + 664 ≤ 2 ^ 64 := hTnw
      refine ⟨hrt1, hdf1', h16', HintsConsts.of_agree hcs
          (fun p hp ↦ hag01 p (hconst p hp).1 (hconst p hp).2) hT
          (by rw [hr1]; simp only [closureFrame]; omega)
          (by rw [hr1]; simp only [closureFrame, initFrame]; omega) (by rw [hr1]; omega),
        by rw [hrdi1, e_rsi]; exact hwd1, hws1,
        ⟨fun b hb ↦ absurd hb List.not_mem_nil, hws1.1, ⟨?_, ?_⟩,
          fun p ⟨r, hr, hin⟩ ↦ by
            rw [List.mem_singleton] at hr; subst hr; exact hsown p (hslotR p hin),
          fun l hl i hi hin ↦ hrt.2.2.2.2.2 l hl i hi (hslotR _ hin)⟩,
        fun i hi ↦ hk21 _ (hk02 _ (hTmap i (by simp only [giantOff, tableBytes] at hi ⊢; omega))),
        ⟨?_, ?_⟩, fun p ⟨r, hr, hin⟩ ↦ by
          rw [List.mem_singleton] at hr; subst hr
          refine hTown' p ?_
          simp only at hin; rw [← hTdef] at hin
          unfold InRange at hin ⊢; simp only [giantOff, tableBytes] at hin ⊢; omega,
        fun l hl i hi hin ↦ hTgot l hl i hi (by
          rw [← hTdef] at hin
          unfold InRange at hin ⊢; simp only [giantOff, tableBytes] at hin ⊢; omega)⟩
      · intro r hr
        simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · unfold NoWrap; rw [hstk1]; clear * - htop hT hj hTap' hof; omega
        · unfold NoWrap; rw [hslotN]; clear * - htop hT hj hTap' hof; omega
      · refine .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
        rw [List.mem_singleton] at he; subst he
        unfold Apart stackRegion; rw [hstk1, hslotN]; clear * - htop hT hj hTap' hof; omega
      · intro r hr
        simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold NoWrap; rw [hstk1]; clear * - htop hT hj hTap' hof; omega
        · unfold NoWrap; rw [hslotN]; clear * - htop hT hj hTap' hof; omega
        · unfold NoWrap; rw [← hTdef, ht]; exact nw656 hTnw'
      · simp only [tableBytes] at hTap
        refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · unfold Apart stackRegion; rw [hstk1, hslotN]; clear * - htop hT hj hTap' hof; omega
          · unfold Apart stackRegion; rw [hstk1, ← hTdef, ht]; simp only [giantOff, closureFrame]; clear * - htop hT hj hTap' hof; omega
        · rw [List.mem_singleton] at he; subst he
          unfold Apart; rw [hslotN, ← hTdef, ht]; simp only [giantOff]; clear * - htop hT hj hTap' hof; omega
    sorry
