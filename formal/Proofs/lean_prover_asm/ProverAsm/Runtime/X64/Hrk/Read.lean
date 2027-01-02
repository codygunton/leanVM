module

public import ProverAsm.Runtime.X64.Hrk.Steps
import all ProverAsm.Runtime.X64.Hrk.Walks

/-!
# `hashmap_random_keys`: the read of `/dev/urandom`

`read_err`: from a failed `read`, std looks its error up (writing `OS_FUNCTIONS`): an interrupted call goes back to
the loop's head, any other error is the function's second real stop. `read_loop`: from the head of the loop the
function reaches its end, by induction on the bytes left and, for one count of them, on the interrupted calls left.
-/

namespace ProverAsm.Runtime.Hrk.Main

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys (code jumpTargets)

public section

variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ0 σ : RtState} {m0 : MachineData} {e : BitVec 64}
  {k ki : Nat}

omit [Host] in
/-- RBX is not zero before the buffer's end. -/
theorem Buf.ne_zero {m : MachineData} (h : Buf m0 m) : reg m .rbx ≠ 0#64 := fun h0 ↦ by
  have := h.1
  rw [h0] at this
  exact absurd this (by decide)

/-- **The look-up of an error**, its low half that of `x`: `EINTR` goes back to the read, any other error stops. -/
theorem os_err (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 129)) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data) {x : BitVec 64}
    (hx : reg st.data .r15 = ((x.setWidth 32).signExtend 64).setWidth 64)
    (hos : WordAt st.data.dmem (la hrkOsFunctions) 8 (la hrkOsTable).toNat)
    (hbad : x.setWidth 32 ≠ 4#32 → NoDevice V e m0)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 137) → Mid rt S σ0 m0 σ st'.data → Quiet σ st.data st'.data →
      SameR st.data st'.data → x.setWidth 32 = 4#32 → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w129 133 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
    trivial (fun w hw i hi ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · rw [List.mem_singleton] at hw
    subst hw
    have hos' : WordAt st.data.dmem (la hrkOsFunctions + BitVec.ofNat 64 0) 8
        ((Sym.ptr 9 0).eval (envAt m0 st.data (Host.addrOf (k + 133)).toBitVec none)).toNat := by
      rw [show (Sym.ptr 9 0).eval (envAt m0 st.data (Host.addrOf (k + 133)).toBitVec none) = la hrkOsTable from
        BitVec.add_zero _, show la hrkOsFunctions + BitVec.ofNat 64 0 = la hrkOsFunctions from BitVec.add_zero _]
      exact hos
    exact hos'.bytes i hi
  rw [List.mem_singleton] at hlf
  subst hlf
  have hc := called_of he hS' hM.toBody h.1 hk hs rfl rfl
  have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
  have hdi : reg st1.data .rdi = ((reg st.data .r15).setWidth 32).setWidth 64 := h.1.regs .rdi _ rfl
  have hpre := (hc.pre he hS hM.toBody).1
  refine intr_ok hi h.2.2.1 (ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _))
    fun st2 hpc2 hrsp2 hd2 hreg2 hdf2 hal ↦ ?_
  have hsv : Regs6 st1.data st2.data := fun r hr ↦
    hreg2 r (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
  have hM2 : Mid rt S σ0 m0 σ st2.data :=
    hc.back he hS' hM ((Run.refl hpre).congr hd2) hsv hrsp2 (hdf2.trans hc.df)
  have hr2 := hr1.trans (.of_saved hsv)
  have hB2 := hr2.buf hB
  refine mwalk he hS' hp hM2.toBody none (fun _ h ↦ nomatch h) w133 0 [(0, 0, 64)] rfl rfl (hpc2.trans h.2.2.2)
    (body_ok hM2.toBody) trivial (fun _ h ↦ nomatch h) fun lf hlf st3 h3 hk3 hs3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · refine fail_end he hS' hp (leaf_body he hS' hM2.toBody h3.1 hk3 hs3 rfl rfl) (fun _ ↦ hbad ?_) h3.2.2
    have h0 := hal.mp (of_decide_eq_true (zero8.symm.trans h3.2.1.1))
    rwa [hdi, hx, low_sext] at h0
  · exact absurd (and64.symm.trans (of_decide_eq_true (eq64.symm.trans h3.2.1.1))) hB2.ne_zero
  · obtain ⟨hM3, hq3⟩ := leaf_mid he hS' hM2 h3.1 hk3 hs3 rfl rfl
    refine cont st3 h3.2.2 hM3 ((hc.quiet.trans fun p _ ↦ by rw [hd2]).trans hq3)
      (hr2.trans ⟨h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl, h3.1.regs .r14 _ rfl⟩) ?_
    have h0 : (reg st2.data .rax).setWidth 8 ≠ 0#8 := of_decide_eq_false (zero8.symm.trans h3.2.1.2.1)
    have h4 := Classical.not_not.mp fun h ↦ h0 (hal.mpr h)
    rw [hdi, hx, low_sext] at h4
    exact h4

/-- **After a failed `read`.** -/
theorem read_err (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hE : ErrnoLocationSpec rt S0 e) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 122)) (hM : Mid rt S σ0 m0 σ st.data) (hB : Buf m0 st.data)
    (hbad : (∀ i < 4, σ.own (e + BitVec.ofNat 64 i)) → ¬ Interrupted st.data.dmem e → NoDevice V e m0)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 137) → Mid rt S σ0 m0 σ st'.data → Quiet σ st.data st'.data →
      SameR st.data st'.data → Interrupted st'.data.dmem e → (∀ i < 4, σ.own (e + BitVec.ofNat 64 i)) →
      Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st') :
    Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  -- The call of `__errno_location`.
  refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w122 124 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
    trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hc := called_of he hS' hM.toBody h.1 hk hs rfl rfl
  have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
  refine errno_call he hS hE hM hc h.2.2 fun st2 hpc2 hM2 hq2 _ hsv2 hax hown ↦ ?_
  have hr2 := hr1.trans (.of_saved hsv2)
  have hex : ∀ a, some e = some a → ErrnoOwned σ st2.data.dmem a := fun a h ↦ Option.some.inj h ▸ hown
  have hx : (envAt m0 st2.data (Host.addrOf (k + 0)).toBitVec (some e)).load 12 0 4 =
      BitVec.ofNat 64 (wordOf st2.data.dmem e 4) := load_word (BitVec.add_zero _) (wordAt_self hown.1)
  -- The error's low half is `errno`'s.
  have key : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + 129) → Mid rt S σ0 m0 σ st3.data →
      Quiet σ st2.data st3.data → SameR st2.data st3.data →
      WordAt st3.data.dmem (la hrkOsFunctions) 8 (la hrkOsTable).toNat →
      reg st3.data .r15 = ((((envAt m0 st2.data (Host.addrOf (k + 0)).toBitVec (some e)).load 12 0 4).setWidth
        32).signExtend 64).setWidth 64 → Eventually (step1 Host.exe) (GoalR N V e rt S σ0 m0 k) st3 :=
    fun st3 hpc3 hM3 hq3 hr3 hos h15 ↦ by
      refine os_err he hS hp hi hpc3 hM3 ((hr2.trans hr3).buf hB) h15 hos
        (fun hne ↦ hbad hown.2.2 fun hin ↦ hne ?_) fun st4 hpc4 hM4 hq4 hr4 hx4 ↦ ?_
      · unfold Interrupted at hin
        rw [hx, hq2.errno hown.2.2, hin]
        decide
      have hq := hq3.trans hq4
      refine cont st4 hpc4 hM4 (hq2.trans hq) ((hr2.trans hr3).trans hr4) ?_ hown.2.2
      unfold Interrupted
      rw [hq.errno hown.2.2]
      have hl : wordOf st2.data.dmem e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
      have h4 := congrArg BitVec.toNat hx4
      rw [hx, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wordOf st2.data.dmem e 4)
        (Nat.lt_trans hl (by decide)), Nat.mod_eq_of_lt hl] at h4
      exact h4
  have hos0 : la hrkOsFunctions + BitVec.ofNat 64 0 = la hrkOsFunctions := BitVec.add_zero _
  refine mwalk he hS' hp hM2.toBody (some e) hex w124 0 [(4, 0, 8)] rfl rfl hpc2
    ⟨hM2.rsp, hM2.rbp, hax.trans (BitVec.add_zero _).symm, trivial⟩ trivial (fun _ h ↦ nomatch h)
    fun lf hlf st3 h3 hk3 hs3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hw := word_written h3.1 (r := 4) (o := 0) (n := 8) (b := la hrkOsFunctions) (sz := 8) rfl (Nat.le_refl _)
      (v := .label hrkOsTable) (fun i hi ↦ by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, h => omega) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [hos0] at hw
    obtain ⟨hM3, hq3⟩ := leaf_stat he hS' hM2 h3.1 hk3 (r := 3) (n := 8) (w := (la hrkOsFunctions, 8)) rfl
      (Nat.le_refl _) hs3 rfl rfl (fun h ↦ nomatch h) (fun h ↦ nomatch h) (by omega) (fun _ ↦ .inr hw)
    refine key st3 h3.2.2 hM3 hq3 ⟨h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl, h3.1.regs .r14 _ rfl⟩ ?_
      (h3.1.regs .r15 _ rfl)
    exact hw
  · obtain ⟨hM3, hq3⟩ := leaf_stat he hS' hM2 h3.1 hk3 (r := 3) (n := 8) (w := (la hrkOsFunctions, 8)) rfl
      (Nat.le_refl _) hs3 rfl rfl (fun h ↦ nomatch h) (fun h ↦ nomatch h) (by omega)
      (fun _ ↦ .of_eq (h3.1.dmem_eq_ro (env_wf he hS' hM2.toBody hex) rfl))
    refine key st3 h3.2.2 hM3 hq3 ⟨h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl, h3.1.regs .r14 _ rfl⟩ ?_
      (h3.1.regs .r15 _ rfl)
    rw [h3.1.dmem_eq_ro (env_wf he hS' hM2.toBody hex) rfl]
    have hmap : Mapped st2.data.dmem (la hrkOsFunctions) 8 := fun i hi ↦
      hM2.run.kept _ ((he.write hS' (r := (la hrkOsFunctions, 8)) (by simp [wrs])).2.1 i hi)
        ((he.write hS' (r := (la hrkOsFunctions, 8)) (by simp [wrs])).2.2.2 i hi)
    have hw := wordAt_self hmap
    have hl : wordOf st2.data.dmem (la hrkOsFunctions) 8 < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    have hc3 := eq64.symm.trans (eval_of_not_false h3.2.1.1)
    have hld := (load_eval (r := 4) (off := 0) (BitVec.add_zero _) hw).symm.trans (of_decide_eq_true hc3)
    have hv : wordOf st2.data.dmem (la hrkOsFunctions) 8 = (la hrkOsTable).toNat := by
      have := congrArg BitVec.toNat hld
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
      exact this
    rw [hv] at hw
    exact hw

/-- **The loop reading `/dev/urandom`**, `a` bounding the bytes left and `n` the interrupted calls. -/
theorem read_loop (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W F : Seen} {A : Label → Int64 → Prop}
    {E D : Nat → Seen → MachineState → Prop} (hX : Ends Cm U I W A e rt S σ0 m0 k E D)
    (hA : A "read" (Host.addrOf (k + 142))) (hW : HrkCallsWith rt Cm U S0 e W)
    (hw : WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F e) (a : Nat) :
    ∀ (q : Nat) (σ : RtState) (st : MachineState), (reg st.data .rbx).toNat ≤ a → I σ st.data.dmem q →
      st.pc = Host.addrOf (k + 137) → Mid rt S σ0 m0 σ st.data → Buf m0 st.data →
      Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 112 ≤ S := Nat.le_trans (Nat.le_add_right 112 S0) hS
  induction a using Nat.strongRecOn with
  | ind a iha =>
  intro q
  induction q using Nat.strongRecOn with
  | ind q ihn =>
  intro σ st ha hn hpc hM hB
  -- The call of `read`.
  refine mwalk he hS' hp hM.toBody none (fun _ h ↦ nomatch h) w137 142 [(0, 0, 64)] rfl rfl hpc (body_ok hM.toBody)
    trivial (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hc := called_of he hS' hM.toBody h.1 hk hs rfl rfl
  have hr1 : SameR st.data st1.data := ⟨h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl⟩
  have hdx : reg st1.data .rdx = reg st.data .rbx := h.1.regs .rdx _ rfl
  have hsi : reg st1.data .rsi = reg st.data .r14 := h.1.regs .rsi _ rfl
  obtain ⟨hcb, hG⟩ := hc.buffer he hS hM.toBody hB
  refine hX.call h.2.2.1 (by rw [h.2.2.2]; exact hA) (by rw [show rspOf st1.data = _ from hc.rsp]; exact own_frame) (fun h ↦ absurd h (by decide)) (CallSpec.apply (hW.read σ) h.2.2.1 ⟨hc.pre he hS hM.toBody, by rw [hdx]; exact ⟨hB.1, hB.2.1⟩,
    by rw [hdx, hsi]; exact hcb⟩) fun st2 hpc2 ⟨hrsp2, hio, hcnt, hdid⟩ Y hE hD ↦ ?_
  have hdid : (F.sup (W.one "read" st1.data st2.data)).read st1.data st2.data := .inr ⟨hdid, rfl, rfl, rfl⟩
  have hle : Seen.Le F (F.sup (W.one "read" st1.data st2.data)) := .left
  generalize F.sup (W.one "read" st1.data st2.data) = F' at hdid hle ⊢
  have hw' : WordAt m0.dmem (la hrkAvail) 1 0 ∨ FellBack F' e := hw.imp_right (.mono hle)
  rw [hdx, hsi] at hio
  rw [hdx] at hcnt
  obtain ⟨σ', hM2, hsv, -, hag⟩ := io_back he hS hM hc hG hio hrsp2
  have hr2 := hr1.trans (.of_saved hsv)
  have hB2 := hr2.buf hB
  refine goal_cut hX hE (C := fun st' ↦ st'.pc = Host.addrOf (k + 137) ∧ Mid rt S σ0 m0 σ' st'.data ∧ Buf m0 st'.data ∧
    ((reg st'.data .rbx).toNat < a ∨ (reg st'.data .rbx).toNat ≤ a ∧ FailedIntr e st2.data ∧ Quiet σ' st2.data st'.data)) ?_ fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  swap
  · rcases h4 with h4 | ⟨h4, h5, h6⟩
    · obtain ⟨n', hn', h7⟩ := hX.start h2.run.inv q
      exact (iha _ h4 n' σ' st' (Nat.le_refl _) hn' h1 h2 h3).mono fun s h ↦ hE F' s (hX.up hle s (h7 F s h))
    · exact (hX.down (hag h5) (hX.frame hn hc.quiet) fun n' hlt hI ↦ (ihn n' hlt σ' st' h4 (hX.frame hI h6) h1 h2 h3).mono (hX.up hle)).mono (hD (.inr (.inl ⟨rfl, h5⟩)) F')
  -- Its result.
  refine mwalk he hS' hp hM2.toBody none (fun _ h ↦ nomatch h) w142 0 [(0, 0, 64)] rfl rfl (hpc2.trans h.2.2.2)
    (body_ok hM2.toBody) trivial (fun _ h ↦ nomatch h) fun lf hlf st3 h3 hk3 hs3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hct : reg st2.data .rax ≠ -1#64 → (reg st2.data .rax).toNat ≤ (reg st2.data .rbx).toNat := fun hne ↦ by
    rw [hr2.1]
    exact hcnt.resolve_left hne
  rcases hlf with rfl | rfl | rfl | rfl | rfl
  · -- `-1`: again after `EINTR`.
    have hax : reg st2.data .rax = -1#64 := (of_decide_eq_true (eq64.symm.trans h3.2.1.1)).trans neg1
    obtain ⟨hM3, hq3⟩ := leaf_mid he hS' hM2 h3.1 hk3 hs3 rfl rfl
    have hr3 := hr2.trans ⟨h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl, h3.1.regs .r14 _ rfl⟩
    refine read_err he hS hp hi hW.errno h3.2.2 hM3 (hr3.buf hB)
      (fun hown hne ↦ ⟨hw', .inr ⟨_, _, hdid, .inl ⟨hax, fun hin ↦ hne ?_⟩⟩⟩) fun st4 hpc4 hM4 hq4 hr4 hin hown ↦ ?_
    · unfold Interrupted at hin ⊢
      rwa [hq3.errno hown]
    have hq := hq3.trans hq4
    have hin2 : Interrupted st2.data.dmem e := by
      unfold Interrupted at hin ⊢
      rw [← hq.errno hown]
      exact hin
    have hr := hr3.trans hr4
    exact .done _ (.inr (.inr ⟨hpc4, hM4, hr.buf hB, .inr ⟨by rw [hr.1]; exact ha, ⟨hax, hin2⟩, hq⟩⟩))
  · exact fail_end he hS' hp (leaf_body he hS' hM2.toBody h3.1 hk3 hs3 rfl rfl)
      (fun _ ↦ ⟨hw', .inr ⟨_, _, hdid, .inr (and64.symm.trans (of_decide_eq_true (eq64.symm.trans h3.2.1.1)))⟩⟩) h3.2.2
  · -- A count above the count asked.
    have h1 := of_decide_eq_true (ult64.symm.trans h3.2.1.1)
    have h2 := of_decide_eq_false (eq64.symm.trans h3.2.1.2.2.1)
    have h1' : (reg st2.data .rbx).toNat < (reg st2.data .rax).toNat := h1
    have := hct fun h ↦ h2 (h.trans neg1.symm)
    omega
  · -- Bytes left.
    have h1 := eq64.symm.trans (eval_of_not_true h3.2.1.1)
    have h1 : reg st2.data .rbx - reg st2.data .rax ≠ 0#64 := fun h0 ↦
      of_decide_eq_false h1 (and64.trans (sub64.trans h0))
    have h2 := of_decide_eq_false (ult64.symm.trans h3.2.1.2.1)
    have h2' : ¬ (reg st2.data .rbx).toNat < (reg st2.data .rax).toNat := h2
    have h0 := of_decide_eq_false (eq64.symm.trans h3.2.1.2.2.1)
    have h0' : reg st2.data .rax ≠ 0#64 := fun h ↦ h0 (and64.trans h)
    have hlt : (reg st2.data .rax).toNat < (reg st2.data .rbx).toNat := by
      refine Nat.lt_of_le_of_ne (Nat.not_lt.mp h2') fun h ↦ h1 ?_
      rw [BitVec.eq_of_toNat_eq h]
      exact BitVec.sub_self _
    have hpos : 0 < (reg st2.data .rax).toNat := Nat.pos_of_ne_zero fun h ↦ h0' (BitVec.eq_of_toNat_eq h)
    obtain ⟨hM3, -⟩ := leaf_mid he hS' hM2 h3.1 hk3 hs3 rfl rfl
    obtain ⟨hB3, hn3⟩ := hB2.next hlt ((h3.1.regs .rbx _ rfl).trans sub64) ((h3.1.regs .r14 _ rfl).trans add64)
    rw [← hr2.1] at ha
    exact .done _ (.inr (.inr ⟨h3.2.2, hM3, hB3, .inl (by omega)⟩))
  · exact ret_goal hM2 (env_wf (ex := none) he hS' hM2.toBody fun _ h ↦ nomatch h) h3.1 rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ h3.2.2

end

end ProverAsm.Runtime.Hrk.Main
