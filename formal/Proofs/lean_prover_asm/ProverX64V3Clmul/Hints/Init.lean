module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.OnceSlot
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Hole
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
open ProverAsm.Statement (AtAllocFailure)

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

/-! ## Numbers

The closure's stack (`Sc + closureFrame` bytes below RSP `r0 - 48 - j`, `j ≤ onceFrame`), the slot
(at `r0 - 16`) and `TABLE` (at `t`) as numbers, `r0` the entry's RSP. -/

theorem apart_num {a b : BitVec 64} {A B n n' : Nat} (ha : a.toNat = A) (hb : b.toNat = B)
    (h : A + n ≤ B ∨ B + n' ≤ A) : Apart a n b n' := by
  unfold Apart; rw [ha, hb]; exact h

theorem stack_slot_num {r0 j Sc : Nat} (hT : Sc + 1536 ≤ r0) (hj : j ≤ 112) :
    r0 - 48 - j - (Sc + 1376) + (Sc + 1376 + 8) ≤ r0 - 16 ∨
      r0 - 16 + 8 ≤ r0 - 48 - j - (Sc + 1376) := by
  omega

theorem stack_data_num {r0 j Sc : Nat} (hT : Sc + 1536 ≤ r0) (hj : j ≤ 112) :
    r0 - 48 - j - (Sc + 1376) + (Sc + 1376 + 8) ≤ r0 - 24 ∨
      r0 - 24 + 8 ≤ r0 - 48 - j - (Sc + 1376) := by
  omega

/-- `a` the closure's stack, `Sc + closureFrame`. Stated with `a`, not `Sc + 1376`: `omega` (and
`isDefEq`) compare `r0 - (Sc + 1536)` with `r0 - (Sc + 1376)` by peeling the offsets one by one,
which reaches the maximum recursion depth. -/
theorem stack_table_num {r0 j a t : Nat} (hT : a + 160 ≤ r0) (hj : j ≤ 112)
    (hTap : t + 664 ≤ r0 - (a + 160) ∨ r0 + 8 ≤ t) :
    r0 - 48 - j - a + (a + 8) ≤ t ∨ t + 664 ≤ r0 - 48 - j - a := by
  omega

theorem sub_sub_self64 (x y : BitVec 64) : x - (x - y) = y := by
  have h := BitVec.add_sub_cancel y (x - y)
  rwa [BitVec.add_comm, BitVec.sub_add_cancel] at h

/-! ## The proof -/

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat}

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem eventually_at {P : MachineState → Prop} {st : MachineState} {pc : Int64}
    (hpc : st.pc = pc) (h : Eventually (step1 Host.exe) P ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) P st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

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
  have hTnw'' : t + 664 ≤ 2 ^ 64 := by rw [← ht]; exact hTnw
  have hT' : Sc + 1536 ≤ r0 := by rw [hS] at hT; omega
  have hTap2 : t + 664 ≤ r0 - (Sc + 1536) ∨ r0 + 8 ≤ t := by rw [hS] at hTap'; omega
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
    refine ⟨?_, ?_, ?_, σ, h, ?_, ?_, fun _ ↦ rfl, ?_, ⟨fun b hb ↦ ?_, fun _ _ hn ↦ by rw [hd2]; exact hn⟩⟩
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
        have hapT := hoffT.frob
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
          (fun p hp ↦ hk21 p (hk02 p hp)) (fun p hp ↦ hag01 p (hconst p hp).1 (hconst p hp).2) hT
          (by rw [hr1]; simp only [closureFrame]; omega)
          (by rw [hr1]; simp only [closureFrame, initFrame]; omega) (by rw [hr1]; omega),
        by rw [hrdi1, e_rsi]; exact hwd1, hws1,
        fun p ⟨r, hr, hin⟩ ↦ by
          rw [List.mem_singleton] at hr; subst hr; exact hsown p (hslotR p hin),
        fun l hl i hi hin ↦ hrt.2.2.2.2.2 l hl i hi (hslotR _ hin),
        fun i hi ↦ hk21 _ (hk02 _ (hTmap i hi)),
        ⟨?_, ?_⟩, fun p ⟨r, hr, hin⟩ ↦ by
          rw [List.mem_singleton] at hr; subst hr
          exact hTown' p hin,
        fun l hl i hi hin ↦ hTgot l hl i hi (by
          rw [← hTdef] at hin
          unfold InRange at hin ⊢; simp only [giantOff, tableBytes] at hin ⊢; omega), ?_⟩
      · intro r hr
        simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · unfold NoWrap; rw [hstk1]; clear * - htop hT hj hTap' hof; omega
        · unfold NoWrap; rw [hrdi1, e_rsi, hdataN]; clear * - htop hT hj hTap' hof; omega
        · unfold NoWrap; rw [hslotN]; clear * - htop hT hj hTap' hof; omega
        · exact hTnw
      · simp only [tableBytes] at hTap
        have hdN : (reg m1 .rdi).toNat = r0 - 24 := by rw [hrdi1, e_rsi, hdataN]
        refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_)
          (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact apart_num hstk1 hdN (stack_data_num hT' hj)
          · exact apart_num hstk1 hslotN (stack_slot_num hT' hj)
          · exact apart_num hstk1 ht (stack_table_num hT' hj hTap2)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · unfold Apart; rw [hdN, hslotN]; clear * - htop hT hj hTap' hof; omega
          · unfold Apart; rw [hdN, ← hTdef, ht]; simp only [tableBytes]; clear * - htop hT hj hTap' hof; omega
        · rw [List.mem_singleton] at he; subst he
          unfold Apart; rw [hslotN, ← hTdef, ht]; simp only [tableBytes]; clear * - htop hT hj hTap' hof; omega
      · -- The constants: apart from the slot (on the entry's stack) and from `TABLE`.
        have hoff : ∀ (a : BitVec 64) (n : Nat), 0 < n → NoWrap a n →
            (∀ q, InRange a n q → ConstByte q) →
            ∀ r ∈ [(slot, 8), (addrOf tableLabel, giantOff + 8)], Apart a n r.1 r.2 := by
          intro a n hn hnw hc r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact apart_of_notIn (n' := 8) hn (by decide) hnw fun i hi hin ↦
              (hconst _ (hc _ hin)).1 (hslotR _ (inRange_off0 hi))
          · refine apart_of_notIn (n' := giantOff + 8) hn (by decide) hnw fun i hi hin ↦ (hconst _ (hc _ hin)).2 ?_
            rw [← hTdef]
            exact inRange_off0 (by simp only [giantOff, tableBytes] at hi ⊢; omega)
        obtain ⟨hl, -, hfa⟩ := hcs
        intro r hr
        exact ⟨fun l hlm ↦ hoff _ 16 (by decide) (hl l hlm).2.2.1
          (fun q hq ↦ .inl ⟨l, hlm, hq⟩) r hr,
          hoff _ 6144 (by decide) hfa.1 (fun q hq ↦ .inr hq) r hr⟩
    clear hTap hTap' hTap2
    -- Numbers: `TABLE`, the `Once` word, the slot, the entry's stack and `Once::call`'s.
    have hs0 : ∀ p, scratch m0 (S + 48) p ↔ r0 - (S + 48) ≤ p.toNat ∧ p.toNat < r0 :=
      fun p ↦ KeccakGkr.scratch_iff hT
    have hscr : ∀ p, scratch m0 (S + 48) p → scratchRet m0 (S + 48) p := fun p hp ↦ by
      rw [hs0] at hp; rw [hsr]; omega
    have hTS : ∀ p, InRange T tableBytes p → ¬ scratchRet m0 (S + 48) p := fun p hp hs ↦ by
      rw [hsr] at hs; rcases hTr p hp with h | h <;> omega
    have hT656T : ∀ p, InRange T (giantOff + 8) p → InRange T tableBytes p := fun p h ↦
      show (p - T).toNat < tableBytes by
        have h' : (p - T).toNat < giantOff + 8 := h
        simp only [giantOff, tableBytes] at h' ⊢; omega
    have hwN : (T + BitVec.ofNat 64 onceOff).toNat = t + 656 := by
      rw [KeccakGkr.toNat_add_of_lt (by rw [ht]; simp only [onceOff]; omega), ht]
    have hWR : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ↔
        t + 656 ≤ p.toNat ∧ p.toNat < t + 656 + 4 := fun p ↦ inR hwN (by omega)
    have hT656 : ∀ p, InRange T (giantOff + 8) p ↔ t ≤ p.toNat ∧ p.toNat < t + (giantOff + 8) :=
      fun p ↦ inR ht (by simp only [giantOff]; omega)
    have hslR : ∀ p, InRange slot 8 p ↔ r0 - 16 ≤ p.toNat ∧ p.toNat < r0 - 16 + 8 :=
      fun p ↦ inR hslotN (by omega)
    have hrsp2N : (rspOf st2.data).toNat = r0 - 48 := by rw [e_rsp, hB]
    have hs2 : ∀ p, scratch st2.data (Sc + closureFrame + onceFrame) p →
        r0 - 48 - S ≤ p.toNat ∧ p.toNat < r0 - 48 := fun p hp ↦ by
      rwa [KeccakGkr.scratch_iff (by rw [hrsp2N]; show S ≤ r0 - 48; omega), hrsp2N] at hp
    have hs2m : ∀ p, scratch st2.data (Sc + closureFrame + onceFrame) p → scratch m0 (S + 48) p :=
      fun p hp ↦ by have := hs2 p hp; rw [hs0]; omega
    have hsr2 : ∀ p, scratchRet st2.data (Sc + closureFrame + onceFrame) p →
        scratchRet m0 (S + 48) p := fun p hp ↦ by
      rw [KeccakGkr.scratchRet_iff (by rw [hrsp2N]; show S ≤ r0 - 48; omega)
        (by rw [hrsp2N]; omega), hrsp2N] at hp
      have hp' : r0 - 48 - S ≤ p.toNat ∧ p.toNat < r0 - 48 + 8 := hp
      rw [hsr]; omega
    -- The vtable's word, off the entry's stack.
    have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 (S + 48) p :=
      fun p hin hs ↦ by
        obtain ⟨hnw, hap, -⟩ := hvoff
        unfold Apart at hap
        unfold NoWrap at hnw
        rw [KeccakGkr.toNat_sub_of_le (by simp only [initFrame]; omega)] at hap
        rw [inR rfl hnw] at hin
        rw [hsr] at hs
        rw [← hr0] at hap
        simp only [initFrame] at hap
        omega
    -- `Once::call`'s precondition.
    have hpreO : RtPre rt (Sc + closureFrame + onceFrame) σ st2.data :=
      RtPre.of_push (j := 48) hrt e_rsp hk02 hs02
    have hdf2' : st2.data.df = false := by rw [hdf2, hdf1]; exact hdf
    have h16' : (rspOf st2.data).toNat % 16 = 8 := by rw [hrsp2N]; omega
    have hw3 : WordAt st2.data.dmem (reg st2.data .rdi) 4 3 := by
      rw [e_rdi]
      exact htw.of_agree fun i hi ↦ hs02 _ fun hin ↦
        hTS _ (hword _ (inRange_off0 hi)) (hB48 _ hin)
    have hnwW : NoWrap (reg st2.data .rdi) 4 := by rw [e_rdi]; unfold NoWrap; rw [hwN]; omega
    have hwOff : ∀ p, InRange (reg st2.data .rdi) 4 p →
        ¬ σ.own p ∧ ¬ scratchRet st2.data (Sc + closureFrame + onceFrame) p := fun p hp ↦ by
      rw [e_rdi] at hp
      exact ⟨hTown' p (hword p hp), fun hs ↦ hTS p (hword p hp) (hsr2 p hs)⟩
    have hgotW : GotApart (reg st2.data .rdi) 4 := by
      rw [e_rdi]; exact fun l hl i hi hin ↦ hTgot l hl i hi (hword _ hin)
    have hvt2 : WordAt st2.data.dmem (reg st2.data .rdx + 32#64) 8
        (Kraken.label! tableClosureLabel).toBitVec.toNat := by
      rw [e_rdx]
      exact hvt.1.of_agree fun i hi ↦ hs02 _ fun hin ↦ hvS _ (inRange_off0 hi) (hB48 _ hin)
    have hvnw : NoWrap (reg st2.data .rdx + 32#64) 8 := by rw [e_rdx]; exact hvt.2
    -- The slot off `Once::call`'s stack (`hvS`) and off `TABLE`, which holds the word.
    have hvOff : ∀ p, InRange (reg st2.data .rdx + 32#64) 8 p →
        ¬ scratchRet st2.data (Sc + closureFrame + onceFrame) p ∧ ¬ InRange (reg st2.data .rdi) 4 p :=
      fun p hp ↦ by
        rw [e_rdx] at hp
        refine ⟨fun hs ↦ hvS p hp (hsr2 p hs), fun hw ↦ ?_⟩
        rw [e_rdi] at hw
        have hin := hword p hw
        have hap := hct.vtable
        unfold Apart at hap
        rw [← hTdef] at hap
        rw [inR rfl hvt.2] at hp
        rw [inR rfl hTnw] at hin
        omega
    -- `__errno_location`'s slot off `TABLE`, so off the word.
    have hET : Apart (reg st2.data .rdi) 4 (gotAddr "__errno_location") 8 := by
      have hap := hcs.2.1.2.2
      unfold Apart at hap ⊢
      rw [← hTdef] at hap
      rw [e_rdi, hwN]
      simp only [tableBytes] at hap
      omega
    -- The closure's stack, from where `Once::call` calls it.
    have hm1 : ∀ m1 j, j ≤ 112 → rspOf m1 = rspOf st2.data - BitVec.ofNat 64 j →
        (rspOf m1).toNat = r0 - 48 - j ∧ ∀ p, scratch m1 (Sc + closureFrame) p →
          r0 - 48 - j - (Sc + 1376) ≤ p.toNat ∧ p.toNat < r0 - 48 - j := by
      intro m1 j hj hrsp1
      have hr1 : (rspOf m1).toNat = r0 - 48 - j := by
        rw [hrsp1, e_rsp, KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
      refine ⟨hr1, fun p hp ↦ ?_⟩
      rw [KeccakGkr.scratch_iff (by rw [hr1]; simp only [closureFrame]; omega), hr1] at hp
      exact hp
    -- The closure's return, as `Once::call` needs it.
    have hret1 : ∀ m1 m2, OnceCallback rt (Sc + closureFrame) σ st2.data m1 →
        TableClosurePost rt Sc σ slot m1 m2 → OnceReturn st2.data m1 m2 := by
      rintro m1 m2 ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, -, -⟩ ⟨hdfm2, σ', g, hpost, -, -, -, -, -, -, hhk⟩
      simp only [onceFrame] at hj
      obtain ⟨hr1, hs1⟩ := hm1 m1 j hj hrsp1
      have hjN : (rspOf st2.data - rspOf m1).toNat = j := by
        rw [hrsp1, sub_sub_self64, BitVec.toNat_ofNat]; omega
      refine ⟨hpost.1, hdfm2, fun p hp ↦ ?_, hhk⟩
      rw [hjN, inR hr1 (by omega), e_rdi] at hp
      rcases hp with hp | hp
      · have hs : scratchRet m0 (S + 48) p := (hsr p).2 (by omega)
        refine (Frame.of_post hpost).get_eq (hsown p hs) (fun h ↦ ?_) (fun h ↦ ?_)
          (hk21 p (hk02 p (hsmap p hs)))
        · have := hs1 p h; omega
        · rcases h with h | h
          · rw [hslR] at h; omega
          · exact hTS p (hT656T p h) hs
      · have hT := hword p hp
        rw [hWR] at hp
        refine (Frame.of_post hpost).get_eq (hTown' p hT)
          (fun h ↦ hTS p hT ((hsr p).2 (by have := hs1 p h; omega))) (fun h ↦ ?_)
          (hk21 p (hk02 p (hTmap' p hT)))
        rcases h with h | h
        · exact hTS p hT (hslotR p h)
        · rw [hT656] at h; simp only [giantOff] at h; omega
    have hcb : ∀ m, m = st2.data → SpecOrStopIn AtAllocFailure (Kraken.label! tableClosureLabel)
        (OnceCallback rt (Sc + closureFrame) σ m)
        (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ TableClosurePost rt Sc σ slot m1 m2) := by
      rintro m rfl m1 hcb1
      exact (hcl hct.linked σ slot m1 (hpre1 m1 hcb1)).mono fun st h ↦
        h.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hret1 m1 st.data hcb1 h3, h3⟩) fun h ↦
          ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h, h⟩
    -- `Once::call`.
    refine eventually_at hpc2.1 (Eventually.bind (honce AtAllocFailure σ (Kraken.label! tableClosureLabel)
      (fun m ↦ m = st2.data) (fun _ m1 m2 ↦ TableClosurePost rt Sc σ slot m1 m2) hcb st2.data
      ⟨rfl, hpreO, hdf2', h16', .inl hw3, hnwW, hwOff, hgotW, hvt2, hvnw, hvOff,
        hcs.2.1.2.1.frame hk02 hsr2, hET⟩) fun st3 h3 ↦ ?_)
    rcases h3 with ⟨hpc3, hrsp3, hsv23, hdf3, hpost3, -, hhk23⟩ | hstop
    swap
    · exact .done _ (.inr hstop.2)
    obtain ⟨m1, m2, ⟨⟨j, hj, hrsp1⟩, -, -, -, hk21, hs21, hrt1⟩, -,
      ⟨-, σ', g, hpost, -, hbuilt, hnoSlot, hnoT, hswap, hhand, -⟩, hk23, hw0, hs23⟩ := hpost3 hw3
    rw [e_rdi] at hw0 hs23
    simp only [onceFrame] at hj
    obtain ⟨-, hs1⟩ := hm1 m1 j hj hrsp1
    have hs1m : ∀ p, scratch m1 (Sc + closureFrame) p → scratch m0 (S + 48) p := fun p hp ↦ by
      have := hs1 p hp; rw [hs0]; omega
    -- The run's effect on the runtime, from the entry to `Once::call`'s return.
    have hF02 : Frame rt σ σ (InRange B 48) (fun _ ↦ False) m0 st2.data :=
      Frame.of_writes hrt hk02 hs02 hB48
    have hF21 : Frame rt σ σ (onceFrameAt st2.data) (InRange (T + BitVec.ofNat 64 onceOff) 4)
        st2.data m1 :=
      ⟨hk21, hrt1.2.1, hrt1.2.2.1, fun p hp ↦ hs21 p fun h ↦ hp (h.elim (fun h ↦ .inr (.inl h))
        fun h ↦ .inr (.inr (.inl (by rw [← e_rdi]; exact h)))), fun _ h ↦ .inl h,
        hrt1.2.2.2.2.1, ⟨rfl, rfl⟩⟩
    have hF12 := Frame.of_post hpost
    have hown2 : ∀ p, ¬ σ.own p → (m0.dmem.get? p).isSome → ¬ InRange slot 8 p →
        ¬ InRange T (giantOff + 8) p → ¬ σ'.own p := fun p h1 h2 h3 h4 ho ↦ by
      rcases hF12.2.2.2.2.1 p ho with h | h | h | h
      · exact h1 h
      · exact KeccakGkr.not_isNone_of_isSome (hk21 p (hk02 p h2)) h
      · exact h3 h
      · exact h4 h
    have hoff23 : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨
        scratch st2.data (Sc + closureFrame + onceFrame) p →
        ¬ σ.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange slot 8 p ∧ ¬ InRange T (giantOff + 8) p := by
      rintro p (h | h)
      · have hT := hword p h
        refine ⟨hTown' p hT, hTmap' p hT, fun hs ↦ hTS p hT (hslotR p hs), fun h' ↦ ?_⟩
        rw [hWR] at h; rw [hT656] at h'; simp only [giantOff] at h'; omega
      · have hs := hscr p (hs2m p h)
        refine ⟨hsown p hs, hsmap p hs, fun h' ↦ ?_, fun h' ↦ hTS p (hT656T p h') hs⟩
        have := hs2 p h; rw [hslR] at h'; omega
    have hF23 : Frame rt σ' σ' (scratch st2.data (Sc + closureFrame + onceFrame))
        (InRange (T + BitVec.ofNat 64 onceOff) 4) m2 st3.data := by
      have hno : ∀ p, InRange (T + BitVec.ofNat 64 onceOff) 4 p ∨
          scratch st2.data (Sc + closureFrame + onceFrame) p → ¬ σ'.own p := fun p h ↦
        let ⟨h1, h2, h3, h4⟩ := hoff23 p h; hown2 p h1 h2 h3 h4
      refine ⟨hk23, rt.inv_frame σ' _ _ hF12.2.1 fun p hp ↦ hs23 p fun h ↦ hno p h hp,
        LiveApart.of_kept hF12.2.2.1 hk23, fun p hp ↦ hs23 p fun h ↦ hp ?_, fun _ h ↦ .inl h,
        GotSlots.of_sameOutside hF12.2.2.2.2.2.1 hs23 (fun l hl i hi h ↦ ?_), ⟨rfl, rfl⟩⟩
      · rcases h with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
      · rcases h with h | h
        · exact hTgot l hl i hi (hword _ h)
        · exact hrt.2.2.2.2.2 l hl i hi (hscr _ (hs2m _ h))
    have hF : Frame rt σ σ' (scratch m0 (S + 48)) (TableMem (some g)) m0 st3.data := by
      refine frame_shift (((hF02.trans hF21).trans hF12).trans hF23) ?_ ?_
      · rintro p (((h | h) | h) | h)
        · rw [inR hB (by omega)] at h; rw [hs0]; omega
        · unfold onceFrameAt at h
          rw [e_rsp, inR (KeccakGkr.toNat_sub_of_le (by rw [hB]; simp only [onceFrame]; omega))
            (by rw [hB]; simp only [onceFrame]; omega), hB] at h
          simp only [onceFrame] at h
          rw [hs0]; omega
        · exact hs1m p h
        · exact hs2m p h
      · rintro p (((h | h) | h | h) | h)
        · exact h.elim
        · exact .inr (.inl (hword p h))
        · refine .inl ⟨hnoSlot p (InRegions.of_mem (List.mem_singleton_self _) h), ?_⟩
          rw [hslR] at h; rw [hs0]; omega
        · exact .inr (.inl (hT656T p h))
        · exact .inr (.inl (hword p h))
    have hhk03 : HoleKept m0 st3.data := (holeKept_of_writes hrt hs02 hB48).trans hhk23
    -- No byte the runtime does not own and that was mapped is in the table's new blocks.
    have hnb : ∀ p, ¬ σ.own p → (m0.dmem.get? p).isSome → ¬ InRegions (g.blocks babyTable) p := by
      rintro p h1 h2 ⟨b, hb, hin⟩
      obtain ⟨-, -, hall⟩ := hhand b hb
      have e : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := (hall _ hin).1
      rw [e] at this
      rcases this with h | h | h
      · exact h1 h
      · exact KeccakGkr.not_isNone_of_isSome (hk21 p (hk02 p h2)) h
      · exact h
    -- `b3`: the locals released, `ret`.
    have hsv02 : Saved m0 st2.data := hm0.saved hm2 hwf rfl q2_keeps
    have hpc3' : st3.pc = Host.addrOf (k + b3Offset) := by rw [hpc3, hpc2.2, Nat.add_assoc, b2_next]
    have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    have hwf3 : (frameEnv m0 st3.data 48 [(T, tableBytes)]).WF :=
      ⟨hwf.noWrap, fun r b n h i hi ↦ hF.1 _ (hwf.mapped r b n h i hi), hwf.disjoint⟩
    have hm3 : Match (frameEnv m0 st3.data 48 [(T, tableBytes)]) rS st3.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show rspOf st3.data = stackBelow m0 48 + BitVec.ofInt 64 8
      rw [hrsp3, e_rsp, show BitVec.ofInt 64 8 = 8#64 by decide]
    refine df_then hdk (exec_at (R := fun st ↦ Match (frameEnv m0 st3.data 48 [(T, tableBytes)])
        q3.out st.data ∧ PcOk (frameEnv m0 st3.data 48 [(T, tableBytes)]) q3.exit
          (Host.addrOf (k + b3Offset + b3.length)) st) hk3 q3.run hwf3
      (fun _ h ↦ by rw [q3_exit] at h; cases h) hpc3' hm3 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st4 ⟨hm4, hpc4⟩ hdf4 ↦ .done _ (.inl ?_)
    rw [q3_exit] at hpc4
    simp only [PcOk] at hpc4
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 q3_mem
    have hsv34 : Saved st3.data st4.data := hm3.saved hm4 hwf3 rfl q3_keeps
    refine ⟨?_, ?_, by rw [hdf4]; exact hdf3, σ', g,
      RtPost.of_frame (fun r hr ↦ (hsv34.1 r hr).trans ((hsv23.1 r hr).trans (hsv02.1 r hr)))
        (hF.congr hd4) fun _ h ↦ h, ?_, (fun hc ↦ by cases hc), hswap,
      ⟨?_, fun p hp hn ↦ by rw [hd4]; exact hhk03 p hp hn⟩⟩
    · -- The return address, kept.
      rw [hpc4]
      refine load_ret (F := 48) (rest := [(T, tableBytes)])
        (StackOk.mono hrt.1 (by simp only [initFrame]; omega)) fun i hi ↦ ?_
      have hiN : (rspOf m0 + BitVec.ofNat 64 i).toNat = r0 + i :=
        KeccakGkr.toNat_add_of_lt (by omega)
      have hs : scratchRet m0 (S + 48) (rspOf m0 + BitVec.ofNat 64 i) := (hsr _).2 (by omega)
      refine hF.get_eq (hsown _ hs) (fun h ↦ ?_) (fun h ↦ ?_) (hsmap _ hs)
      · rw [hs0] at h; omega
      · rcases h with h | ⟨g', hg', h⟩
        · exact hTS _ h hs
        · cases hg'
          exact hnb _ (hsown _ hs) (hsmap _ hs) h
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs .rsp _ q3_rsp]
      exact frame_rsp (m := st3.data) (rest := [(T, tableBytes)]) 48 8
    · -- `TABLE`: built, the word `0`.
      rw [hd4]
      refine ⟨fun i hi ↦ hF.1 _ (hTmap i hi), hTnw, fun p ⟨r, hr, hin⟩ ↦ ?_, hTgot, hw0, ?_⟩
      · rw [List.mem_singleton] at hr; subst hr
        by_cases h656 : InRange T (giantOff + 8) p
        · exact hnoT p (InRegions.of_mem (List.mem_singleton_self _) h656)
        · exact hown2 p (hTown' p hin) (hTmap' p hin) (fun hs ↦ hTS p hin (hslotR p hs)) h656
      · obtain ⟨hg, hgi, hbl, hdj⟩ := hbuilt
        have hag : ∀ p, InRange T (giantOff + 8) p ∨ InRegions (g.blocks babyTable) p →
            st3.data.dmem.get? p = m2.dmem.get? p := fun p hp ↦ hs23 p fun h ↦ by
          obtain ⟨h1, h2, -, h4⟩ := hoff23 p h
          rcases hp with hp | hp
          · exact h4 hp
          · exact hnb p h1 h2 hp
        refine ⟨hg.of_agree fun p hp ↦ hag p (hp.imp (fun h ↦ ?_) id),
          WordAt.of_agreeIn (b := T) (N := giantOff + 8) hgi (Nat.le_refl _) fun p hp ↦ hag p (.inl hp),
          fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hk23 _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩, hdj⟩
        show (p - T).toNat < giantOff + 8
        have h' : (p - T).toNat < gpowBytes := h
        simp only [gpowBytes, giantOff] at h' ⊢
        omega
    · -- The table's blocks, handed out by the closure.
      intro b hb
      obtain ⟨hmap, hnw, hall⟩ := hhand b hb
      refine ⟨fun i hi ↦ by rw [hd4]; exact hk23 _ (hmap i hi), hnw, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, -⟩ := hall i hi
      have h1' : σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone = true := by
        rcases h1 with h | h | h
        · exact .inl h
        · exact .inr (KeccakGkr.isNone_of_kept (fun p h ↦ hk21 p (hk02 p h)) h)
        · exact h.elim
      refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
      rcases h1' with h | h
      · exact hsown _ hs h
      · exact KeccakGkr.not_isNone_of_isSome (hsmap _ hs) h

end

#guard_axioms ProverX64V3Clmul.Hints.Init.table_init_spec

end ProverX64V3Clmul.Hints.Init
