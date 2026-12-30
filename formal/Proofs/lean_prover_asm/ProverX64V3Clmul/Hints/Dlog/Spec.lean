module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Dlog.Call
public import ProverX64V3Clmul.Hints.Init.Seq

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
open ProverX64V3Clmul.Runtime (AllocAbort)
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

variable [Host] {C : RunCfg} {V : TableView} {k Sc : Nat}

/-- **`bounded_dlog`'s outcome under the run `C`**: `out` is `boundedDlog x nbits` (the tag word `1` and the `u128` at `16` for
`Some`, `0` for `None`), and `TABLE` is published in the blocks of `h`. -/
structure DlogOut (C : RunCfg) (V : TableView) (S : Nat) (σ σ' : RtState) (tb : Option GPowHdr) (h : GPowHdr) (m m' : MachineData) :
    Prop where
  rt : RtPost C.rt (dlogStack S) σ σ' (fun p ↦ InRange (reg m .rdi) 32 p ∨ TableMem (some h) p) m m'
  tab : TabOut C V (dlogStack S) σ σ' tb h m m'
  own : NotOwned σ' [(reg m .rdi, 32)]
  tag : WordAt m'.dmem (reg m .rdi) 8
    (if (boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩ ((reg m .rdx).setWidth 32).toNat).isSome then 1 else 0)
  zero : WordAt m'.dmem (reg m .rdi + 8#64) 8 0
  val : ∀ v, boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩ ((reg m .rdx).setWidth 32).toNat = some v →
    WordAt m'.dmem (reg m .rdi + 16#64) 16 v

/-- **`bounded_dlog` under the run `C`**, given the moves at `TABLE`'s `Once` word and `OnceLock::initialize`'s run. -/
theorem dlog_run (hC : C.Ok) (hp : Placed code k) (T : TableRun C V Sc) (hinit : Init.InitIn C V Sc) (σ : RtState)
    (tb : Option GPowHdr) :
    C.FnS AllocAbort (dlogStack Sc) (Kraken.label! boundedDlogLabel) (DlogIn C V Sc σ tb)
      (fun m m' ↦ m'.df = false ∧ ∃ σ' h, DlogOut C V Sc σ σ' tb h m m') := by
  intro m0 H hstk
  obtain ⟨hrt, -, -, hcs, ⟨-, homap, hdis, hnown, hgot⟩, hom, -, htab0, -, -, -, -, hct, hrd⟩ := id H
  set S := dlogStack Sc with hSdef
  have hS : S = Sc + 1584 := rfl
  obtain ⟨hT, htop, -⟩ := hrt.1
  set E := rspOf m0 with hE
  set r0 := E.toNat with hr0
  have hE0 : (rspOf m0).toNat = r0 := rfl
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
  have hsr : ∀ p, scratchRet m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 + 8 := fun p ↦ scratchRet_iff hT htop
  have hfr56 : ∀ i < 56, scratchRet m0 S (stackBelow m0 48 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hsr, toNat_add_of_lt (by rw [h48]; omega), h48]; omega
  -- The lookup.
  have hlkm : lookupL ∈ lookupLabels := by simp [lookupLabels, lookupL]
  obtain ⟨-, hal, hlA⟩ := hcs.1 lookupL hlkm
  refine to_b1 hC hp T hinit H hstk (fun st h ↦ .inr h) fun st σ1 h M ↦ ?_
  set d1 := st.data.dmem with hd1
  refine setup hp hC M.pc M.rsp M.rdi M.rsi M.rdx M.r13 M.df T htab0.1.1 M.out.tab.2 ⟨M.frame.2.1, M.frame.2.2.1, M.frame.2.2.2.2.2.1⟩
    (fun i hi d ↦ hrd _ (.inl (.inl ⟨_, hlkm, inRange_off0 hi⟩)) d) M.lookup hal hlA.1
    (hct.lookups lookupL hlkm) fun st2 hin hco hcr hr14 hrsi ↦ ?_
  set nb := ((reg m0 .rdx).setWidth 32).toNat with hnb
  have hG : (BitVec.ofNat 64 (maxGiant nb)).toNat = maxGiant nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxGiant_pos_lt nb).2]
  -- `out`: mapped and apart from the baby table's slots.
  have hoO : ∀ i < 32, ¬ σ.own (out + BitVec.ofNat 64 i) := fun i hi ↦ hnown _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩
  have homap1 : Mapped d1 out 32 := fun i hi ↦ M.frame.kept_at (homap i hi) (hoO i hi) (M.outOff _ (inRange_off0 hi))
  have hslb : (h.index.slots, 16 * babyTable.index.slots.size) ∈ h.blocks babyTable := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have hoap : Apart out 32 (idxOf h).slots (16 * (idxOf h).n) := by
    have hn2 := hco.n_pos
    refine apart_of_notIn (by decide) (by omega) honw fun i hi hin ↦ M.outOff _ hin (.inr ⟨h, rfl, ?_⟩)
    exact ⟨_, hslb, inRange_off0 hi⟩
  have hgs : kOf giantW = giantStep := (kOf_eq rfl).symm
  refine outer hp hC hco hcr homap1 hom honw hoap (res := boundedDlog ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ nb)
    (fun st' A ↦ ?_) (maxGiant nb) 0 _ st2 (by rw [hG]; rfl) (by rw [hG]; exact (maxGiant_pos_lt nb).1)
    hin hr14 hrsi (by rw [hgs]; rfl)
  -- The return.
  set res := boundedDlog ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ nb with hres
  have hk1' : Kept d1 st'.data.dmem := A.kept
  have hsO : ∀ p, scratchRet m0 S p → ¬ InRange out 32 p := fun p hs hp ↦ by
    rw [hsr] at hs; rw [inRange_num rfl hoN] at hp; omega
  have hsT : ∀ p, scratchRet m0 S p → ¬ TableMem (some h) p := fun p hs ↦ by
    have hsown := hrt.2.2.2.1 p hs
    have hsm := stackOk_mapped hrt.1 hs
    rintro (ht | ⟨g, hg, ht⟩)
    · exact tab_off_stack hrt.1 H.tab H.tabOff H.blkOff p (.inl ht) hs
    · cases hg
      cases tb with
      | none => exact (M.out.fresh rfl p ht).elim hsown (not_isNone_of_isSome hsm)
      | some g' => exact tab_off_stack hrt.1 H.tab H.tabOff H.blkOff p (.inr ⟨h, (M.out.step rfl).symm, ht⟩) hs
  have hpu' : DPushed m0 st'.data.dmem := by
    refine M.pushed.of_agree (by omega) htop fun p h1 h2 ↦ A.same p fun hin ↦ ?_
    rw [inRange_num (show (out + 16#64).toNat = out.toNat + 16 by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)])
      (by omega)] at hin
    omega
  have hfrmap : Mapped st'.data.dmem (stackBelow m0 48) 56 := fun i hi ↦ by
    have hs := hfr56 i hi
    exact hk1' _ (M.frame.kept_at (stackOk_mapped hrt.1 hs) (hrt.2.2.2.1 _ hs) (hsT _ hs))
  have hfoap : Apart (stackBelow m0 48) 56 out 32 := by
    unfold Apart; rw [h48]; omega
  have htag : (if res.isSome then 1 else 0) < 2 ^ 64 := by split <;> decide
  have hr10 : reg st'.data .r10 = BitVec.ofNat 64 (if res.isSome then 1 else 0) := by
    rw [A.r10]; split <;> rfl
  refine exit17 hp hC hstk48 (fun i hi ↦ hC.stk_mine (hstk _ (hfr56 i hi))) hom A.pc A.rsp A.rdi hr10 htag hfrmap hpu' A.r13
    (fun i hi ↦ hk1' _ (homap1 i hi)) honw hfoap fun st'' hpc'' hrsp'' hsv hso hk hw0 hw8 hdf'' ↦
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
    rcases M.frame.2.2.2.2.1 p ho with h' | h' | h'
    · exact hnown p ⟨_, List.mem_singleton_self _, hp⟩ h'
    · exact not_isNone_of_isSome (homap.isSome_of_inRange hp) h'
    · exact M.outOff p hp h'
  have hF := KeccakGkr.Frame.ext M.frame hk1'' hso1 hown hgot
  refine ⟨σ1, h, IndexNewProof.rtPost_of_frame hsv
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr h) (fun p hp ↦ ?_) (fun p hp ho hm ↦ hk1'' p (hp.elim
        (fun h' ↦ homap1.isSome_of_inRange h') fun h' ↦ M.keptTab p h' ho hm)),
    ⟨T.tab_keep M.out.tab hso1 M.outOff, M.out.step, M.out.swap, fun b hb ↦ ?_, M.out.fresh,
      M.out.hole.trans (HoleKept.of_sameOutside hso1 fun p hp ↦ homap1.isSome_of_inRange hp)⟩, fun p hp ↦ ?_, hw0, hw8,
    fun v hv ↦ ?_⟩
  · rcases hp with hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inr (.inl hp)))
  · obtain ⟨hmap, hnw, hall⟩ := M.out.handed b hb
    exact ⟨fun i hi ↦ hk1'' _ (hmap i hi), hnw, hall⟩
  · obtain ⟨r, hr, hin⟩ := hp
    rw [List.mem_singleton] at hr; subst hr
    exact hown p hin
  · refine (A.val v hv).of_agree fun i hi ↦ hso _ fun hin ↦ ?_
    have ha : (out + 16#64).toNat = out.toNat + 16 := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_of_lt (by omega)]
    rw [inRange_num rfl (by omega), toNat_add_of_lt (by rw [ha]; omega), ha] at hin
    omega

/-- **`bounded_dlog` meets its contract** (`DlogSpec`) in the program's own run, from `Once::call`'s contract and the runs of
`TABLE`'s closure. -/
theorem dlog_spec {rt : Runtime} {ki : Nat} (hC : (seqCfg rt).Ok) (hp : Placed code k)
    (hpi : Placed ProverX64V3Clmul.Execute.HintsGPowClosure0.code ki) (honce : OnceCallSpec rt (Sc + closureFrame))
    (hcl : ∀ C' : RunCfg, C'.OkW → C'.rt.budget = rt.budget → ClosureIn C' Sc) : DlogSpec rt (Init.initStack Sc) := by
  have T := Init.table_run_seq hC honce
  intro σ tb m ⟨hrt, hdf, h16, hcs, hout, hofft, htab, htoff, hvt, hvoff, hct, htboff⟩
  refine (dlog_run hC hp T (Init.table_init_run hC hpi T hcl) σ tb m ⟨hrt, hdf, h16, hcs, hout, fun _ _ _ ↦ ⟨trivial, trivial⟩, hofft,
    .of_seq htab hrt.2.2.1, htoff, htboff, hvt, hvoff, hct, fun _ _ _ ↦ trivial⟩ fun _ _ ↦ trivial).mono fun st h ↦ h.imp_left ?_
  rintro ⟨h1, h2, h3, σ', h, D⟩
  have O := D.tab
  have hgot : (Init.seqView).got tb h = tableNew tb (some h) := by cases tb <;> rfl
  have hsw := O.swap; have hha := O.handed
  rw [hgot] at hsw hha
  refine ⟨h1, h2, h3, σ', h, D.rt, O.tab.to_seq fun b hb ↦ (hsw b).2 ?_, O.step, hsw, hha, D.own, D.tag, D.zero, D.val, O.hole⟩
  cases tb with
  | none => exact .inr hb
  | some g =>
    cases O.step rfl
    exact .inl ⟨(htab.2.2.2.2.2.2.2.1 b hb).1, List.not_mem_nil⟩

end

#guard_axioms ProverX64V3Clmul.Hints.DlogProof.dlog_run
#guard_axioms ProverX64V3Clmul.Hints.DlogProof.dlog_spec

end ProverX64V3Clmul.Hints.DlogProof
