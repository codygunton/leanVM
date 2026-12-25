module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Dlog.Call

/-!
# `bounded_dlog` meets `DlogSpec`

`dlog_spec`: from `OnceLock::initialize`'s contract (`TableInitSpec`), `bounded_dlog` on the pinned
build meets its contract. The run: the entry and the table's initialization (`to_b1`), the setup
(`setup`), the loop over the giant steps against `bsgsLoop` (`outer`), and the return (`exit17`).
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Hints.FindProof (kOf kOf_eq add_sub_toNat)

public section

/-- `maxGiant` is a positive `u64`. -/
theorem maxGiant_pos_lt (n : Nat) : 0 < maxGiant n ∧ maxGiant n < 2 ^ 64 := by
  unfold maxGiant
  split
  · refine ⟨?_, UInt64.toNat_lt _⟩
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))]
    exact Nat.two_pow_pos _
  · exact ⟨by decide, by decide⟩

/-- The pushes stay where memory agrees on the frame from `E - 40` and the return address. -/
theorem DPushed.of_agree {m0 : MachineData} {d d' : DataMem} (h : DPushed m0 d)
    (hT : 48 ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hag : ∀ p, (rspOf m0).toNat - 40 ≤ p.toNat → p.toNat < (rspOf m0).toNat + 8 →
      d'.get? p = d.get? p) : DPushed m0 d' := by
  have h48 : (stackBelow m0 48).toNat = (rspOf m0).toNat - 48 := KeccakGkr.toNat_sub_of_le hT
  have hw : ∀ o v, 8 ≤ o → o + 8 ≤ 48 →
      WordAt d (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
    hw.of_agree fun i hi ↦ hag _
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
        toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
      (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
        toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
  exact ⟨hw 8 _ (by decide) (by decide) h.rbx, hw 16 _ (by decide) (by decide) h.r12,
    hw 24 _ (by decide) (by decide) h.r14, hw 32 _ (by decide) (by decide) h.r15,
    hw 40 _ (by decide) (by decide) h.rbp, fun j hj ↦ by
      rw [hag _ (by rw [toNat_add_of_lt (by omega)]; omega)
        (by rw [toNat_add_of_lt (by omega)]; omega)]
      exact h.ret j hj⟩

variable [Host] {k : Nat}

/-- **`bounded_dlog` meets its contract** (`DlogSpec`), from `OnceLock::initialize`'s. -/
theorem dlog_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Sd : Nat}
    (hinit : TableInitSpec rt Sd) : DlogSpec rt (Sd + initFrame) := by
  intro σ tb m0 hpre
  obtain ⟨hrt, -, -, hcs, ⟨-, homap, hdis, hnown, hgot⟩, -, -, -, -, -, hct, -⟩ := id hpre
  set S := Sd + initFrame + dlogFrame with hSdef
  have hif : initFrame = 48 := rfl
  have hdlf : dlogFrame = 48 := rfl
  obtain ⟨hT, htop, -⟩ := hrt.1
  set E := rspOf m0 with hE
  set r0 := E.toNat with hr0
  have hr0' : (rspOf m0).toNat = r0 := rfl
  set out := reg m0 .rdi with hout
  have hstkN : (E - BitVec.ofNat 64 S).toNat = r0 - S := KeccakGkr.toNat_sub_of_le hT
  have honw : NoWrap out 32 := hdis.1 (out, 32) (by simp)
  have hoN : out.toNat + 32 ≤ 2 ^ 64 := honw
  -- `out` is apart from the stack.
  have hoap0 : out.toNat + 32 ≤ r0 - S ∨ r0 + 8 ≤ out.toNat := by
    have hap := List.rel_of_pairwise_cons hdis.2 (List.mem_singleton_self (out, 32))
    unfold Apart stackRegion at hap
    rw [hstkN] at hap
    simp only at hap
    omega
  have hstk48 : StackOk m0 48 := StackOk.mono hrt.1 (by omega)
  have h48 : (stackBelow m0 48).toNat = r0 - 48 := KeccakGkr.toNat_sub_of_le (r := E) (S := 48)
    (by rw [← hr0]; omega)
  -- The lookup.
  have hlkm : lookupL ∈ lookupLabels := by simp [lookupLabels, lookupL]
  obtain ⟨-, hal, hlA⟩ := hcs.1 lookupL hlkm
  refine to_b1 hp hdk hinit hpre (fun st h ↦ .inr h) fun st σ1 h M ↦ ?_
  set d1 := st.data.dmem with hd1
  have hk01 : Kept m0.dmem d1 := M.frame.1
  refine setup hp hdk M.pc M.rsp M.rdi M.rsi M.rdx M.r13 M.df M.tab M.lookup hal hlA.1
    (hct.1 lookupL hlkm) fun st2 hin hco hr14 hrsi ↦ ?_
  set nb := ((reg m0 .rdx).setWidth 32).toNat with hnb
  have hG : (BitVec.ofNat 64 (maxGiant nb)).toNat = maxGiant nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxGiant_pos_lt nb).2]
  -- `out`: mapped and apart from the baby table's slots.
  have homap1 : Mapped d1 out 32 := fun i hi ↦ hk01 _ (homap i hi)
  have hslb : (h.index.slots, 16 * babyTable.index.slots.size) ∈ h.blocks babyTable := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have hoap : Apart out 32 (idxOf h).slots (16 * (idxOf h).n) := by
    have hn2 := hco.n_pos
    refine apart_of_notIn (by decide) (by omega) honw fun i hi hin ↦ M.outOff _ hin (.inr ⟨h, rfl, ?_⟩)
    exact ⟨_, hslb, inRange_off0 hi⟩
  have hgs : kOf giantW = giantStep := (kOf_eq rfl).symm
  refine outer hp hdk hco homap1 honw hoap (res := boundedDlog ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ nb)
    (fun st' A ↦ ?_) (maxGiant nb) 0 _ st2 (by rw [hG]; rfl) (by rw [hG]; exact (maxGiant_pos_lt nb).1)
    hin hr14 hrsi (by rw [hgs]; rfl)
  -- The return.
  set res := boundedDlog ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ nb with hres
  have hk1' : Kept d1 st'.data.dmem := A.kept
  have hk0' : Kept m0.dmem st'.data.dmem := fun p hp ↦ hk1' p (hk01 p hp)
  have hpu' : DPushed m0 st'.data.dmem := by
    refine M.pushed.of_agree (by omega) htop fun p h1 h2 ↦ A.same p fun hin ↦ ?_
    rw [inRange_num (show (out + 16#64).toNat = out.toNat + 16 by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)])
      (by omega)] at hin
    omega
  have hfrmap : Mapped st'.data.dmem (stackBelow m0 48) 56 := fun i hi ↦ hk0' _ (hstk48.2.2 i hi)
  have hfoap : Apart (stackBelow m0 48) 56 out 32 := by
    unfold Apart; rw [h48]; omega
  have htag : (if res.isSome then 1 else 0) < 2 ^ 64 := by split <;> decide
  have hr10 : reg st'.data .r10 = BitVec.ofNat 64 (if res.isSome then 1 else 0) := by
    rw [A.r10]; split <;> rfl
  refine exit17 hp hdk hstk48 A.pc A.rsp A.rdi hr10 htag hfrmap hpu' A.r13
    (fun i hi ↦ hk0' _ (homap i hi)) honw hfoap fun st'' hpc'' hrsp'' hsv hso hk hw0 hw8 hdf'' ↦
    .done _ (.inl ⟨hpc'', hrsp'', hdf''.trans A.df, ?_⟩)
  -- Memory from `b1`: changed only at `out`.
  have hso1 : SameOutside d1 st''.data.dmem (InRange out 32) := by
    intro p hp
    rw [inRange_num rfl hoN] at hp
    refine (hso p fun h ↦ hp ?_).trans (A.same p fun h ↦ hp ?_)
    · rw [inRange_num rfl (by omega)] at h; omega
    · rw [inRange_num (show (out + 16#64).toNat = out.toNat + 16 by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)])
        (by omega)] at h
      omega
  have hk1'' : Kept d1 st''.data.dmem := fun p hp ↦ hk p (hk1' p hp)
  have hown : ∀ p, InRange out 32 p → ¬ σ1.own p := fun p hp ho ↦ by
    have hm := homap _ hp
    rw [add_sub_toNat] at hm
    rcases M.frame.2.2.2.2.1 p ho with h' | h' | h'
    · exact hnown p ⟨_, List.mem_singleton_self _, hp⟩ h'
    · exact not_isNone_of_isSome hm h'
    · exact M.outOff p hp h'
  have hF := IndexNewProof.Frame.ext M.frame hk1'' hso1 hown hgot
  refine ⟨σ1, h, IndexNewProof.rtPost_of_frame hsv
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr h) fun p hp ↦ ?_,
    DlogTableAt.of_agree M.tab hk1'' fun p hp ↦ hso1 p fun hin ↦ M.outOff p hin hp, M.step, M.swap,
    HandedAll.kept M.handed hk1'', fun p hp ↦ ?_, hw0, hw8, fun v hv ↦ ?_,
    M.hole.trans (HoleKept.of_sameOutside hso1 fun p hp ↦ homap1.isSome_of_inRange hp)⟩
  · rcases hp with hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inr (.inl hp)))
  · obtain ⟨r, hr, hin⟩ := hp
    rw [List.mem_singleton] at hr; subst hr
    exact hown p hin
  · refine (A.val v hv).of_agree fun i hi ↦ hso _ fun hin ↦ ?_
    have ha : (out + 16#64).toNat = out.toNat + 16 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)]
    rw [inRange_num rfl (by omega), toNat_add_of_lt (by rw [ha]; omega), ha] at hin
    omega

end

#guard_axioms ProverX64V3Clmul.Hints.DlogProof.dlog_spec

end ProverX64V3Clmul.Hints.DlogProof
