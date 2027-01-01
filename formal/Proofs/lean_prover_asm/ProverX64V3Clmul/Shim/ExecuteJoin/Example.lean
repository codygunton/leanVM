import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverAsm.Witness.ColdRandom
import ProverAsm.Heavy

/-!
# A proper call of `leanvm_prover_execute`, on one host (x86-64)

**`proper_call`**: the premises of `ExecuteCorrect` hold together, with no premise, on `ColdLib.host2` at the first call of a process, for an input on which the executor halts. **`legal_call`**: so there is a legal call (`Call.Legal`), and the theorems
of the join are not empty.

**`proper_again`**: if a proper call returns, the same call is proper again in the memory that it left, and `between_refl` the caller may do nothing between the two. So what the text says of a later call is not empty either.

**It is a consistency example on a model library**, as `Witness/ColdCall.lean`: no real process, one input of one instruction, an empty output buffer, and no pool. The execution is some one that exists (`exists_trace`). That it returns, or which end it has,
is not said.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Hrk (CallSpec HrkCallsOn)
open ProverAsm.Statement ProverAsm.Statement.Closed
open ProverAsm.Witness ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverAsm.Witness.FirstCall (mX stackX startX)
open ProverX64V3Clmul.DispKit (LibDf Trace exists_trace)

private theorem apartOf {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k) (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint hn hk ha hb h

section
variable [Host] {p : Thread} {σ σ' : RtState} {K K' : BitVec 64 → Prop} {m : MachineData} {a : Args} {st : MachineState}

/-- **After a return the caller may do nothing at all.** -/
theorem between_refl (h : Closed.Returned p K σ a m K' σ' st) : Between p K' σ' st.data σ' st.data :=
  ⟨⟨⟨rfl, rfl⟩, h.library.2.1, fun _ _ ↦ rfl, h.apart, fun _ hc _ ↦ hc, fun _ hc ↦ .inl hc⟩, h.hole, h.library⟩

/-- The caller's registers at the same call once more: those of the first call, in the memory that it left. -/
def again (m : MachineData) (st : MachineState) : MachineData := { m with dmem := st.data.dmem }

/-- **After a return the same call is proper again**, on the input's bytes that are data memory. So the theorem's part on a later call is not empty, if a call returns. -/
theorem proper_again (C : Proper p K σ a m) (h : Closed.Returned p K σ a m K' σ' st) : Proper p K' σ' { a with R := InMem a.R m.dmem } (again m st) := by
  have off : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → ¬ (σ.own q ∨ K q ∨ (m.dmem.get? q).isNone) := fun hq hs hx ↦ by
    have hc := C.own _ hq
    rcases hx with hx | hx | hx
    · exact hc.1 hx
    · exact hc.2 hx
    · exact ProverAsm.Runtime.not_none_of_some hs hx
  have stay : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := fun hq hs ↦ h.mapped _ hs (C.own _ hq).1 (C.own _ hq).2
  have same : ∀ {q}, CallByte a.n 8 a.R a.buf a.cap m q → (m.dmem.get? q).isSome → ¬ OutRegion (reg m .rsi) a.buf a.cap 8 q → ¬ InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q → st.data.dmem.get? q = m.dmem.get? q := fun hq hs h1 h2 ↦
    h.memory _ fun hx ↦ by
      have ho := off hq hs
      rcases hx with hx | hx | hx | hx | hx
      · exact h1 hx
      · exact h2 hx
      · exact ho (.inl hx)
      · exact ho (.inr (.inl hx))
      · exact ho (.inr (.inr hx))
  have stk : ∀ {q}, InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q → scratchRet m a.n q := fun hq ↦ inRange_le hq (Nat.le_add_right _ _)
  have struct : ∀ {q}, InRange (reg m .rsi + BitVec.ofNat 64 16) 16 q → InRange (reg m .rsi) 32 q := fun hq ↦ by
    have := C.wrap
    unfold NoWrap at this
    unfold InRange at hq ⊢
    bv_omega
  have inp : ∀ q, InMem a.R m.dmem q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    same (.inl hq.1) hq.2 (fun hx ↦ hx.elim (fun hx ↦ (C.apart.1 q hq.1).1 (struct hx)) (C.apart.1 q hq.1).2.1) fun hx ↦ (C.apart.1 q hq.1).2.2 (stk hx)
  exact {
    valid := C.valid
    hints := C.hints
    input := InputAt.congr (inputAt_mapped C.input) inp
    output := by
      obtain ⟨h1, h2, hw, hm, hb⟩ := C.output
      have hw32 : ∀ i < 32, InRange (reg m .rsi) 32 (reg m .rsi + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add hi
      refine ⟨h1, h2, ⟨hw.1, fun i hi ↦ ⟨(hw.2 i hi).1, fun j hj ↦ ?_, (hw.2 i hi).2.2⟩⟩, fun i hi ↦ ?_, fun hc ↦ ?_⟩
      · have hi2 : i < 2 := by simpa using hi
        have hj8 : j < 8 := by simpa [leBytes] using hj
        have hb := (hw.2 i hi).2.1 j hj
        have e : at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 j = reg m .rsi + BitVec.ofNat 64 (8 * i + j) := ProverAsm.Model.End.Repr.addr_add ..
        have hr := hw32 (8 * i + j) (by omega)
        refine Eq.trans ?_ hb
        show st.data.dmem.get? (at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 j) = m.dmem.get? (at' (reg m .rsi) (8 * i) + BitVec.ofNat 64 j)
        refine same (.inr (.inl (e ▸ hr))) (by rw [hb]; rfl) (fun hx ↦ hx.elim (fun hx ↦ ?_) ((C.apart.2.1 _ (e ▸ hr)).1)) fun hx ↦ (C.apart.2.1 _ (e ▸ hr)).2 (stk hx)
        rw [e] at hx
        have hx : InRange (reg m .rsi + BitVec.ofNat 64 16) 16 (reg m .rsi + BitVec.ofNat 64 (8 * i + j)) := hx
        unfold InRange at hx
        have : 8 * i + j < 16 := by omega
        bv_omega
      · have e : at' (reg m .rsi) 16 + BitVec.ofNat 64 i = reg m .rsi + BitVec.ofNat 64 (16 + i) := ProverAsm.Model.End.Repr.addr_add ..
        have hr := hw32 (16 + i) (by omega)
        rw [← e] at hr
        exact stay (.inr (.inl hr)) (hm i hi)
      · obtain ⟨b1, b2, b3, b4⟩ := hb hc
        exact ⟨b1, b2, fun i hi ↦ stay (.inr (.inr (.inl (inRange_add hi)))) (b3 i hi), b4⟩
    width := C.width
    wrap := C.wrap
    align := C.align
    flag := C.flag
    stack := ⟨C.stack.1, C.stack.2.1, fun i hi ↦ stay (.inr (.inr (.inr (inRange_add hi)))) (C.stack.2.2 i hi)⟩
    room := C.room
    apart := ⟨fun q hq ↦ C.apart.1 q hq.1, C.apart.2⟩
    own := fun q hq ↦ by
      have hc : CallByte a.n 8 a.R a.buf a.cap m q := hq.imp_left And.left
      have hs : (m.dmem.get? q).isSome := by
        rcases hq with hq | hq | hq | hq
        · exact hq.2
        · obtain ⟨i, hi, rfl⟩ := range_offset hq
          obtain ⟨-, -, hw, hm, -⟩ := C.output
          by_cases h16 : i < 16
          · have hi2 : i / 8 < 2 := by omega
            have hb := (hw.2 (i / 8) (by simpa using hi2)).2.1 (i % 8) (by simpa [leBytes] using Nat.mod_lt i (by decide))
            have e : at' (reg m .rsi) (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = reg m .rsi + BitVec.ofNat 64 (8 * (i / 8) + i % 8) := ProverAsm.Model.End.Repr.addr_add ..
            rw [e, Nat.div_add_mod] at hb
            exact Option.isSome_iff_exists.2 ⟨_, hb⟩
          · have hb := hm (i - 16) (by omega)
            have e : at' (reg m .rsi) 16 + BitVec.ofNat 64 (i - 16) = reg m .rsi + BitVec.ofNat 64 (16 + (i - 16)) := ProverAsm.Model.End.Repr.addr_add ..
            rwa [e, Nat.add_sub_of_le (by omega)] at hb
        · have h0 : a.cap ≠ 0 := by
            rintro h0
            have hq : InRange a.buf (8 * a.cap) q := hq
            rw [h0] at hq
            exact Nat.not_lt_zero _ hq
          exact BarFix.mapped (C.output.2.2.2.2 h0).2.2.1 hq
        · exact BarFix.mapped C.stack.2.2 hq
      exact ⟨fun hx ↦ off hc hs (h.own q hx), fun hx ↦ off hc hs (or_left_comm.1 (h.kept q hx))⟩
    heap := fun b hb ↦ by
      rcases h.blocks b hb with hl | hn
      · exact C.heap b hl
      · have hw := h.library.2.1.2.2 b hb
        refine ProverX64V3Clmul.Shim.ExecuteJoin.apartOf hw.2.1 ?_ hw.2.2.2.2.1 (Nat.succ_pos _) fun q hq hx ↦ off (.inr (.inr (.inr hx))) (BarFix.mapped C.stack.2.2 hx) (hn q hq)
        have h1 := C.stack.1
        have h2 := C.stack.2.1
        show (rspOf m - BitVec.ofNat 64 a.n).toNat + (a.n + 8) ≤ 2 ^ 64
        rw [ProverAsm.Runtime.Fragment.sub_toNat h1]
        omega }

end

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **The premises of `ExecuteCorrect` hold together** at a first call of a process, on one execution. -/
theorem proper_call : ∃ (p : Thread) (σ : RtState) (m : MachineData) (a : Args) (r : Nat → MachineState) (e : BitVec 64), CodeLoaded ∧ Placement p ∧ Library p ∧ Started p σ m ∧ Proper p p.file σ a m ∧
    Trace r ∧ r 0 = ⟨m, Kraken.label! executeLabel⟩ ∧ HrkCallsOn r p.rt p.rt.budget e anyAnswer ∧ PoolUninit m.dmem ∧ ∃ ex, a.x.execution = .ok ex := by
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := 400) (lib := 0) (by omega) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  have I := loadedF hostFacts2 hX
  rw [← stack_eqF (k := 0) (B := B)] at I
  have V := inputF (k := 0) (B := B) hostFacts2
  obtain ⟨T, hT, hT0⟩ := exists_trace ⟨mX Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), Kraken.label! executeLabel⟩
  have hx := exec_link windows2
  refine ⟨⟨wrt B, tbP, PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel, Sw⟩, (bF 0 B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).σ₀, _, ⟨wInput, argR, 0#64, 0, Shim.frameSize + (bF 0 B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).S⟩, T, bumpW, ?_, ?_, ?_, ?_, ?_, hT, hT0, ?_, ?_, CallInput.executes⟩
  · exact fun f hf ↦ (List.mem_append.1 hf).elim (list2 f) (more2 f)
  · exact ⟨⟨I.link, I.held.cellsNoWrap, I.held.cellsGot, I.held.cellsOff, I.held.cellsApart, hx.path⟩, fun l hl ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact fun h ↦ Nat.ne_of_gt hx.tablePos (congrArg BitVec.toNat h)
      · exact tables_pos windows2, hx.tableAt⟩
  · exact ⟨hR, .of_contracts dfKept2 hR, getenv2 _ _⟩
  · exact {
      file := I.file
      loader := I.loader
      there := fun r hr ↦ (List.mem_append.1 hr).elim (fun hr ↦ (I.held.held r hr).1) fun hr ↦ (I.held.cells r hr).1
      apart := fun q ⟨r, hr, hq⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ ⟨((I.held.held r hr).2 q hq).1, ((I.held.held r hr).2 q hq).2.1⟩) fun hr ↦ ⟨((I.held.cells r hr).2 q hq).1, ((I.held.cells r hr).2 q hq).2.1⟩
      fresh := I.first
      thread := startX hostFacts2
      hole := V.hole
      library := ⟨V.rt.2.1, V.rt.2.2.1, V.rt.2.2.2.2.1⟩ }
  · exact {
      valid := CallInput.valid_input
      hints := (by decide +kernel : ProverAsm.Model.Segments.eventsFit wInput.adv = true)
      input := V.input
      output := V.output
      width := (by decide : 0 < 2 ^ 32)
      wrap := V.outWrap
      align := V.align
      flag := V.df
      stack := V.rt.1
      room := by
        refine ⟨?_, ?_⟩
        · refine Nat.le_trans ?_ (Nat.le_add_left _ _)
          show B + 32768 ≤ 130160
          omega
        · show B + 8224 ≤ Sw
          omega
      apart := ⟨fun q hq ↦ ⟨(V.areas q hq).1, (V.areas q hq).2.1, (V.areas q hq).2.2.1⟩, fun q hq ↦ ⟨(V.out q hq).1, (V.out q hq).2.1⟩, fun q hq ↦ (V.buf q hq).1⟩
      own := fun q hq ↦ by
        have key : ∀ r ∈ imageRegions pinnedImage tbP, InRange r.1 r.2 q → False := fun r hr hx ↦ by
          have h := (List.mem_append.1 hr).elim (fun hr ↦ (I.held.held r hr).2 q hx) fun hr ↦ (I.held.cells r hr).2 q hx
          refine h.2.2 ?_
          rcases hq with hq | hq | hq | hq
          · exact .inl hq
          · exact .inr (.inl hq)
          · exact .inr (.inr (.inl (by simpa using hq)))
          · exact .inr (.inr (.inr hq))
        have no : ¬ InRange (0#64 : BitVec 64) (8 * 0) q := by simp [InRange]
        refine ⟨?_, fun hK ↦ hK.elim (fun ⟨r, hr, hx⟩ ↦ key r hr hx) fun hg ↦ hg ?_⟩
        · rcases hq with hq | hq | hq | hq
          · exact (V.areas q hq).2.2.2
          · exact (V.out q hq).2.2
          · exact absurd hq no
          · exact V.rt.2.2.2.1 q hq
        · rcases hq with hq | hq | hq | hq
          · exact V.got q (.inl hq)
          · exact V.got q (.inr (.inl hq))
          · exact absurd hq no
          · exact fun l hl i hi hx ↦ V.rt.2.2.2.2.2 l hl i hi (by
              rw [ProverAsm.Runtime.BarFix.one hx] at *
              exact hq)
      heap := fun _ h ↦ nomatch h }
  · have h := (hrkCalls_of_lib dfKept2 entropy2 libc_in B B).on hT
    have weak : ∀ {l : Label} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}, (∀ m m', Q m m' → Q' m m') → CallSpec (DispKit.CallThen T) l P Q → CallSpec (DispKit.CallThen T) l P Q' := fun hQ h m hm i hi ↦
      (h m hm i hi).imp_left fun ⟨j, hj, h1, h2, h3⟩ ↦ ⟨j, hj, h1, h2, hQ _ _ h3⟩
    exact ⟨h.errno, fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.getrandom σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.syscall σ), fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, h.2.1, trivial⟩) (h.read σ),
      fun σ ↦ weak (fun _ _ h ↦ ⟨h.1, trivial⟩) (h.open64 σ)⟩
  · exact I.first.once (poolLabel, 8) (by decide +kernel)

/-- **There is a legal call.** -/
theorem legal_call : ∃ c : Call, AllPlaced ∧ c.Legal := by
  obtain ⟨p, σ, m, a, -, -, hl, hL, hB, hS, hC, -⟩ := proper_call
  obtain ⟨c, hc, -⟩ := legal_of hL hB (inv_start hL hS) hC
  exact ⟨c, ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩, hc⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.proper_again
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.proper_call
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.legal_call
