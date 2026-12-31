module

public import ProverAsm.Contract.Prove.WarmRestart
public import ProverAsm.Contract.Prove.RunArgs
import ProverAsm.Heavy

/-!
# Where the pool's threads are at directive 118 of `prove_execution`

Two facts that `layout::build` asks of a pool that is set up, at the state where it starts:

- `At118At.tls_fixed`: no thread-local byte of a worker is one that the image fixes;
- `At118At.thread_off`: if the `Once` word of worker 0 is `0`, its thread's record is off what the build reads
(`buildReads`: the run, the lanes' `Vec`, the program's header and its instructions).

`warmBase_entry` gives the warm state that both start from at `prove_execution`'s entry, so after `execute_with`,
whether an earlier call set the pool up or
`execute_with` did. The warm set holds the workers' storage and each started worker's record. The caller's objects and
blocks are off this set
(`ProveExecutionHeldPre`), and no code from the entry to 118 dispatches or writes a held byte (`At118At.held`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 HeadRepr HeadPre headPre_of rsp_num)
open LeanVM LeanVM.Prover

public section

/-! ## The entry -/

section
variable {cold : Option Nat}
variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop}
    {σ0 σ σs : RtState} {m0 mx ms : MachineData}
  {H : BitVec 64 → Prop} {S : Nat} {tb cell : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64}
      {cap : Nat}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
      {ρ : Nat}

/-- **`SharedEntry` with the entry itself as the start**: it names the start only to say that a pool that was set up
there still is. -/
theorem SharedEntry.rebase [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx) :
    SharedEntry XR rt tb cell off σ mx Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx := by
  obtain ⟨h1, ⟨⟨H₁, H₂, ⟨a, b, c, -⟩, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, ⟨⟨H₁, H₂, ⟨a, b, c, rfl, fun hu ↦ ⟨⟨rfl, rfl⟩, hu⟩⟩, h2⟩, h3⟩, h4⟩

/-- **The warm state at `prove_execution`'s entry**, for a pool that is set up there (`hp`): by an earlier call, or by a
dispatch of `execute_with`. -/
theorem warmBase_entry [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 S σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem)
    (hp : ¬ PoolUninit mx.dmem) :
    ∃ T pool wp sc, WarmBase σ mx tb off S 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧ GPowTablesAt σ mx.dmem ∧
      ProveExecutionHeldPre (warmHold σ tb T pool wp sc mx.dmem) callRepr XR rt S σ x program bl e ks ebl kbl ρ mx ∧
      (2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem) :=
  warmBase_shared h.rebase himg hZ hu hp

end

/-! ## What the build reads -/

section
variable {cold : Option Nat} [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {HS : HoldSet}
    {S T : Nat}
    {σ σ1 : RtState} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {me mx d m1 : MachineData} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
      {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
      {ρ : Nat}
  {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat} {q : BitVec 64}

omit [Host] in
/-- A byte of the three parts of the frame that the code from 69 to 118 may write is in the frame, and not in the word
at `192(%rsp)`. -/
private theorem layout_frame (htop : (rspOf d).toNat + 2888 ≤ 2 ^ 64) (hq : InRegions (proveLayoutOfLoc.frame d) q) :
    Fragment.InFrag d 2888 q ∧ ∀ i < 8, q ≠ frameAt d 192 + BitVec.ofNat 64 i := by
  have num : ∀ {k}, k < 2888 → (frameAt d k).toNat = (rspOf d).toNat + k := fun hk ↦ Sym.toNat_add_ofNat _ _ (by omega)
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨j, hj, rfl⟩ := range_offset hx
  have off : ∀ {o n}, o + n ≤ 2888 → j < n → (o + n ≤ 192 ∨ 200 ≤ o) → Fragment.InFrag d 2888
      (frameAt d o + BitVec.ofNat 64 j) ∧
      ∀ i < 8, frameAt d o + BitVec.ofNat 64 j ≠ frameAt d 192 + BitVec.ofNat 64 i := fun {o n} h1 h2 h3 ↦
    ⟨inFrag_slot h1 h2, fun i hi he ↦ by
      have h := congrArg BitVec.toNat he
      rw [Sym.toNat_add_ofNat _ _ (by rw [num (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by
          rw [num (by omega)]; omega), num (by omega), num (by omega)] at h
      omega⟩
  simp only [proveLayoutOfLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact off (o := 0) (n := 144) (by decide) hj (.inl (by decide))
  · exact off (o := 152) (n := 40) (by decide) hj (.inl (by decide))
  · exact off (o := 200) (n := 2688) (by decide) hj (.inr (by decide))

/-- **A byte off the call's stack at 118** is as at the entry, if it was data memory and none of the runtime's there. -/
theorem At118At.kept_byte (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hh : HeadPre rt S σ a
    B mx)
    (hm : (mx.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ scratchRet mx (S + hF.P + 8) q) : m1.dmem.get? q = mx.dmem.get? q := by
  have hA := h1.head
  obtain ⟨bs, ⟨-, -, -, -, -, hsame⟩, -⟩ := h1.layout
  have e1 : d.dmem.get? q = mx.dmem.get? q := hA.same q fun hx ↦
    hs (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in hh.run hx))
  refine (hsame q ?_).trans e1
  have hn := rsp_num hh.run hA.rsp
  have htop := hh.run.top
  have hT := hh.run.T
  have hP : hF.P = 2936 := rfl
  rintro (hx | hx | hx | hx)
  · exact ho hx
  · exact hs (hA.stack hh rfl (Nat.le_refl _) (.inl hx))
  · rw [e1] at hx
    exact ProverAsm.Runtime.not_none_of_some hm hx
  · exact hs (hA.stack hh rfl (Nat.le_refl _) (.inr (layout_frame (by omega) hx).1))

/-- **The run's address at 118** is the entry's RDX. -/
theorem At118At.exec (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hh : HeadPre rt S σ a B mx)
    :
    proveBuildLoc.exec m1 = reg mx .rdx := by
  have hA := h1.head
  obtain ⟨bs, ⟨hr, -, -, -, -, hsame⟩, -⟩ := h1.layout
  have hn := rsp_num hh.run hA.rsp
  have htop := hh.run.top
  have hT := hh.run.T
  have hP : hF.P = 2936 := rfl
  have key : wordOf m1.dmem (frameAt d 192) 8 = wordOf d.dmem (frameAt d 192) 8 := ProverAsm.Runtime.wordOf_congr fun i
      hi ↦ by
    have hst : scratchRet mx (S + hF.P + 8) (frameAt d 192 + BitVec.ofNat 64 i) :=
      hA.stack hh rfl (Nat.le_refl _) (.inr (inFrag_slot (o := 192) (n := 8) (by decide) hi))
    have num : (frameAt d 192 + BitVec.ofNat 64 i).toNat = (rspOf d).toNat + 192 + i := by
      have h192 : (frameAt d 192).toNat = (rspOf d).toNat + 192 := Sym.toNat_add_ofNat _ _ (by omega)
      rw [Sym.toNat_add_ofNat _ _ (by omega), h192]
    refine hsame _ ?_
    rintro (hx | hx | hx | hx)
    · exact hh.run.pre.2.2.2.1 _ hst hx
    · have h0 := Fragment.sub_toNat (x := rspOf d) (n := S + 8) (by omega)
      unfold scratch at hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega), num] at hx
      omega
    · obtain ⟨j, hj, he⟩ := range_offset hst
      exact ProverAsm.Runtime.not_none_of_some (hA.kept _ (by rw [he]; exact hh.run.pre.1.2.2 j hj)) hx
    · exact (layout_frame (by omega) hx).2 i hi rfl
  show BitVec.ofNat 64 (wordOf m1.dmem (rspOf m1 + BitVec.ofNat 64 192) 8) = _
  rw [hr]
  refine (congrArg (BitVec.ofNat 64) (key.trans hA.exec)).trans ?_
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **What the build reads is in one of the caller's objects**: the execution, the lanes' `Vec`, the program or a block
of the program. -/
theorem At118At.reads_in [CallShape] (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre HS callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hq : InRegions (buildReads proveBuildLoc m1) q) :
    ∃ o ∈ ([(reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .rsi, 216)] : List (BitVec 64 × Nat)) ++ bl,
      InRange o.1 o.2 q := by
  obtain ⟨hpre, -, -, -⟩ := h
  obtain ⟨a, B, hh, -, -⟩ := headPre_of hX hpre
  obtain ⟨⟨hrt, -, hprog, -, -, hlive, -, -, -, -, -, hobj⟩, -⟩ := hpre
  obtain ⟨bs, -, -, -, hregs, -⟩ := h1.layout
  have h12 : reg m1 .r12 = reg mx .rsi :=
    (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans (h1.head.args .rsi (by simp))
  have hbx : reg m1 .rbx = reg mx .rcx :=
    (hregs (.rbx, fun m ↦ reg m .rcx) (by simp [proveLayoutOfLoc])).trans (h1.head.args .rcx (by simp))
  have hex := h1.exec hh
  -- the program's words are as at the entry
  have word : ∀ {k}, k + 8 ≤ 216 → wordOf m1.dmem (Statement.Commit.off (reg mx .rsi) k) 8 = wordOf mx.dmem
      (Statement.Commit.off (reg mx .rsi) k) 8 :=
    fun {k} hk ↦ ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
      obtain ⟨g1, -, g3⟩ := hobj (reg mx .rsi, 216) (by simp)
      rw [Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]
      exact h1.kept_byte hh (g1 _ (show k + i < 216 by omega)) (g3 _ (show k + i < 216 by omega)).1
          (g3 _ (show k + i < 216 by omega)).2
  obtain ⟨r, hr, hx⟩ := hq
  simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hex] at hx
    exact ⟨_, List.mem_cons_self, hx⟩
  · have hx : InRange (reg m1 .rbx) 24 q := hx
    rw [hbx] at hx
    exact ⟨(reg mx .rcx, 24), by simp, hx⟩
  · have hx : InRange (reg m1 .r12) 24 q := hx
    rw [h12] at hx
    exact ⟨(reg mx .rsi, 216), by simp, Nat.lt_of_lt_of_le hx (show 24 ≤ 216 by decide)⟩
  · -- the instructions are in a block of the program's
    have hx : InRange (BitVec.ofNat 64 (wordOf m1.dmem (Statement.Commit.off (reg m1 .r12) 8) 8))
        (48 * wordOf m1.dmem (Statement.Commit.off (reg m1 .r12) 16) 8) q := hx
    rw [h12, word (by decide), word (by decide)] at hx
    obtain ⟨⟨p, ⟨cp, hv0, -, hv2, hle, -⟩, -⟩, -⟩ := progAt_of_programAt hprog fun b hb ↦
        (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1
    have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv0).2
    have w2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv2).2
    have hle : wordOf mx.dmem (Statement.Commit.off (reg mx .rsi) 16) 8 ≤ cp := by rw [w2]; exact hle
    have hcp : cp ≠ 0 := fun h0 ↦ by
      have : (q - BitVec.ofNat 64 (wordOf mx.dmem (Statement.Commit.off (reg mx .rsi) 8) 8)).toNat < _ := hx
      omega
    have hb : (BitVec.ofNat 64 (wordOf mx.dmem (Statement.Commit.off (reg mx .rsi) 8) 8), 48 * cp) ∈ bl := by
      have hc : fieldOf mx.dmem (reg mx .rsi) 0 = cp := by
        show wordOf mx.dmem (reg mx .rsi + BitVec.ofNat 64 (8 * 0)) 8 = cp
        rw [Nat.mul_zero, BitVec.add_zero]
        exact w0
      rw [hprog.2.2]
      unfold ProverAsm.Model.End.programBlocks
      simp only [List.append_assoc]
      refine List.mem_append_left _ ?_
      unfold ProverAsm.Model.End.vecBlock
      rw [hc, ite_eq_right_of_eq_false _ _ (eq_false hcp)]
      exact List.mem_singleton_self _
    exact ⟨_, List.mem_append_right _ hb, Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left _ hle)⟩

/-- **What the build reads is off the set that the call holds.** -/
theorem At118At.reads_off [CallShape] (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre HS callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hq : InRegions (buildReads proveBuildLoc m1) q) :
    ¬ HS.F q := by
  obtain ⟨o, ho, hx⟩ := h1.reads_in hX h hq
  obtain ⟨⟨⟨-, -, -, -, -, hlive, -⟩, -⟩, hH, hO, hL⟩ := h
  rcases List.mem_append.mp ho with ho | ho
  · refine fun hf ↦ hO.range (b := o) ?_ q hf hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    tauto
  · have mem := List.mem_append_left kbl (List.mem_append_left ebl ho)
    exact fun hf ↦ hH.not_live (hlive _ mem) (hL _ mem) hf hx

end

/-! ## The two facts at 118 -/

section
variable {cold : Option Nat} [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime}
    {S T n unit cap off : Nat}
    {σ₀ σ σ1 : RtState}
  {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches} {m₀ mx d m1 : MachineData}
      {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
      {ρ : Nat}

/-- **A started worker's record is held**, at any state where the warm set is. -/
theorem WarmBase.record_held (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) (h2 : 2 ≤ T)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem) (h0 : ProverAsm.Runtime.WordAt m1.dmem
    (onceAddr wp 0) 4 0) {q : BitVec 64}
    (hq : InRange (threadOf m1.dmem wp 0) threadBytes q) : (warmHold σ₀ tb T pool wp sc m₀.dmem).F q := by
  obtain ⟨-, harr, hrec, -⟩ := W.poolReady.1.2.2.2.2.2.2.1 h2
  have same : ∀ j < workerBytes, m1.dmem.get? (wp + BitVec.ofNat 64 j) = m₀.dmem.get? (wp + BitVec.ofNat 64 j) :=
      fun j hj ↦
    h.same _ (.inr (.inr ⟨_, harr, .inl ⟨h2, .inr (.inl rfl)⟩, inRange_offset (Nat.lt_of_lt_of_le hj
        (Nat.le_mul_of_pos_right _ (by omega)))⟩))
  have ho : ProverAsm.Runtime.WordAt m₀.dmem (onceAddr wp 0) 4 0 := h0.of_agree fun i hi ↦ by
    unfold onceAddr
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (same _ (show workerBytes * 0 + workerOnce + i < workerBytes by unfold workerBytes workerOnce; omega)).symm
  have ht : threadOf m1.dmem wp 0 = threadOf m₀.dmem wp 0 := congrArg (BitVec.ofNat 64) (ProverAsm.Runtime.wordOf_congr
      fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact same _ (show workerBytes * 0 + i < workerBytes by unfold workerBytes; omega))
  rw [ht] at hq
  exact .inr (.inr ⟨_, (hrec 0 (by omega) ho).1, .inl ⟨h2, .inr (.inr (.inl ⟨0, by omega, ho, rfl⟩))⟩, hq⟩)

/-- **No thread-local byte of a worker is one that the image fixes.** -/
theorem WarmBaseAt.tls_fixed (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) :
    ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q := W.cells

/-- **The record of worker 0's thread, if it has one, is off what the build reads.** -/
theorem At118At.thread_off [CallShape] (W : WarmBase σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (h1 : At118At none rt (warmHold σ₀ tb T pool wp sc m₀.dmem) m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre (warmHold σ₀ tb T pool wp sc m₀.dmem) callRepr XR rt (S + hF.P + 8) σ x program bl e ks
    ebl kbl ρ mx) (h2 : 2 ≤ T)
    (h0 : ProverAsm.Runtime.WordAt m1.dmem (onceAddr wp 0) 4 0) :
    RegionsApart [(threadOf m1.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m1) := by
  rintro q ⟨r, hr, hq⟩ hx
  obtain rfl := List.mem_singleton.mp hr
  exact h1.reads_off hX h hx (W.record_held h2 h1.held h0 hq)

end

end

#guard_axioms warmBase_entry
#guard_axioms At118At.reads_off
#guard_axioms WarmBaseAt.tls_fixed
#guard_axioms At118At.thread_off

end ProverAsm.Contract.Prove.EntryImage
