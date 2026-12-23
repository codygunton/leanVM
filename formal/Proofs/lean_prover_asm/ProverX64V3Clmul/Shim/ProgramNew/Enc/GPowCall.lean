module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.After

/-!
# A call of `g_pow` from the encode loop

`gpow_call`: at a call leaf of `g_pow` from an inner cut `A` of the arm of instruction `pc` (`F`,
`TABLES` built), its argument `e` the tuple's word `x - 80`, the machine reaches the cut `B` after
the call with that word known (ghost `x`, RAX), or a stop entry (`GPowSpec` is a `SpecOrStop`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Shim (gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- A callee's scratch stack, entered `fsz` below the entry's RSP, is the function's outer
memory. -/
theorem scratch_out (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf r.m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : scratch d Sc a) :
    Out r.σ0 S r.m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hr.2
  have h1 : (rspOf d).toNat = (rspOf r.m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega), h1] at h
  refine .inr ?_
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState}

/-- **The bytes the function only reads, at a leaf** that writes the frame only, from a cut whose
dirty ranges are the frame's, `TABLES`' or born regions': as at the entry, off `TABLES`. -/
theorem keep_leaf (hr : r.Ok rt S) (hS : fsz ≤ S)
    (hA : At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) A P g st) (hdo : DirtyOk A = true)
    (h23 : g 23 = addrOf gPowTablesLabel) (hc0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt r.k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) :
    Keep r.σ0 S r.m0 st1.data := fun a ha ht => by
  rw [(hm.sameOutside_within hA.wf hw) a fun hx => ha.2.2 (frame_stack hr.2 hS
    (inLim_frame hr.2 hS hA hc0 hl hx).1 (inLim_frame hr.2 hS hA hc0 hl hx).2)]
  exact mine_kept hr.2 hS hA hdo ha (by rw [h23]; exact ht)

end


/-! ## The call -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- The ghosts after a call whose only result is RAX, into ghost `x`. -/
theorem gC_rax_ne {E : Env} {d : MachineData} {x q : Nat} (hq : q ≠ x) :
    gC [] [(.rax, x)] [] E d q = E.vars q := by
  have h1 : ([(Reg64.rax, x)].find? fun p => p.2 == q) = none := by simp [Ne.symm hq]
  unfold gC
  rw [h1]
  rfl

theorem gC_rax {E : Env} {d : MachineData} {x : Nat} :
    gC [] [(.rax, x)] [] E d x = reg d .rax := by
  unfold gC
  simp

/-- **A call of `g_pow`** from an inner cut `A` of instruction `pc`'s arm (`F`, `TABLES` built):
its argument `e` the tuple's word `x - 80`, to the cut `B` after it with that word known (ghost `x`,
RAX), or a stop entry. `A`'s regions are the base regions and the instruction, and from `12` on
parts of `TABLES`' buffers. -/
theorem gpow_call (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc)
    {A B : Cut2} {pc j : Nat} {known : List Nat} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At S A (F rt r pc j known true) g st)
    (hrs : ∀ q < 12, A.rs[q]? = rs12[q]?) (hlab : A.labels = labsIdx) (hdo : DirtyOk A = true)
    (hext : ∀ q b n, 12 ≤ q → (A.regions g)[q]? = some (b, n) → ∀ o < n,
      ∃ blk ∈ gPowBlocks st1.data.dmem, ∃ k < blk.2,
        b + BitVec.ofNat 64 o = blk.1 + BitVec.ofNat 64 k)
    {Sy : SState} (hm : Match (A.envAt r.k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call gPowLabel i))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {e : Nat} (hrdi : (reg st1.data .rdi).toNat % 2 ^ 32 = e)
    {x : Nat} (hx : 80 ≤ x ∧ x < 100)
    (htup : ∀ op, r.prog[pc]? = some op → (tupOf op).getD (x - 80) 0 = gPowWord e)
    (hBi : B.i = i) (hok : callOk2 [] [(.rax, x)] [] A B 12 Sy lim [(8, 0, 56)] [] = true)
    (hBlen : B.rs.length ≤ 12) (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ [(8, 0, 56)]).all (covered [] [x] A B) = true) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', r.At S B (F rt r pc j ((x - 80) :: known) true) g' st2) ∨ AtStop st2) st1 := by
  have hpre := hr.2
  have hS' : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hc0 : A.rs[0]? = some (17, fsz + 8) := hrs 0 (by omega)
  obtain ⟨hcore, hop, htp, hbuilt⟩ := hA.p
  have hcore1 := core_leaf hpre hS' hA hc0 hm hw hl hcore (g' := g) fun _ _ _ => rfl
  have hb1 : Built st1.data := built_leaf hpre hS' hA hc0 hm hw hl (hbuilt rfl)
  have h23 : g 23 = addrOf gPowTablesLabel :=
    base_ghost hA (hrs 8 (by omega)) (by rw [hlab]; rfl)
  have hkeep := keep_leaf hr hS' hA hdo h23 hc0 hm hw hl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = rspOf r.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (A.envAt r.k g st.data).base 0 + BitVec.ofInt 64 0 = _
    have hb0 : (A.envAt r.k g st.data).regions[0]? = some (g 17, fsz + 8) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hc0]; rfl
    rw [Env.base_eq hb0, base17 hA]
    exact BitVec.add_zero _
  obtain ⟨hpcl, -, -, -, h35, hencg, hrtin, hws⟩ := hcore1
  have h33 := hencg.2.2.2.1
  obtain ⟨hdf1, σ, hrt, htab, hkl, hnl, how, hnf, hnt⟩ := hrtin
  have htok := tablesOk_call hpre hS hrt htab hnf hrsp1 hkeep
  have hP : GPowPre rt Sc σ e st1.data := by
    refine ⟨rtPre_call hpre hS hrt hk0 hrsp1, hdf1, ?_, stackOffLive_call hpre hS hrt.2.1.1 hnf hrsp1,
      hrdi, htok, constsOk_call hpre hS hrt hrsp1 hk0 hkeep⟩
    have h8 := hpre.2.2.1
    have hf : fsz = 544 := rfl
    rw [hrsp1, toNat_sub_ofNat (by omega)]
    omega
  -- a region byte of `A` is the frame's, the function's to read, or a live block's
  have hreg : ∀ q b n, (A.regions g)[q]? = some (b, n) → ∀ o < n,
      RegOk r.σ0 S r.m0 σ (b + BitVec.ofNat 64 o) := fun q b n hb o ho => by
    by_cases hq : q < 12
    · exact (base_regOk hr hS' hA hrs hlab hpcl h33 h35 hq hb ho).elim .inl (fun h => .inr (.inl h))
    · obtain ⟨blk, hblk, k, hk, he⟩ := hext q b n (by omega) hb o ho
      exact .inr (.inr ⟨blk, gPowBlocks_live htab hblk, k, hk, he⟩)
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hgp σ e) hP hBi
    (σ := []) (res := [(.rax, x)]) (resM := []) (p := 12) (lim := lim) (clim := [(8, 0, 56)])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hq
  obtain ⟨σ', hdf2, ⟨hpost, hownW⟩, hkl', hnl', hprov', htab', hbw, hsame, hrax⟩ := hq
  have hT : ∀ i < 56, st2.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := hsame hb1
  have hgb := gPowBlocks_frame hT
  have hg' : ∀ q, q ≠ x → gC [] [(.rax, x)] [] (A.envAt r.k g st.data) st2.data q = g q :=
    fun q hq => gC_rax_ne hq
  have hb8 : (A.envAt r.k g st.data).regions[8]? = some (g 23, 56) := by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hrs 8 (by omega)]; rfl
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := (pre_tables hpre).2.1.1
  refine ⟨CallEff.of_rtpost_in hpost hk0 (fun a h => (hrt.2.2 a h).imp .inl id)
      (fun a h => .inl (scratch_out hr hS hrsp1 h)) (fun a h => ?_)
      (fun q b n hb o ho => hk1 _ (hA.wf.mapped q b n hb o ho))
      (fun q b n hb o ho hx => hx.elim (regOk_not_own hpre hS' hrt (hreg q b n hb o ho))
        (regOk_not_scratch hpre hS hnf hrsp1 (hreg q b n hb o ho))),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hBlen,
    (fun q (hq : q ∈ B.aliases) => absurd (hBal ▸ hq) List.not_mem_nil),
    (fun q (hq : q ∈ B.bounds) => absurd (hBbd ▸ hq) List.not_mem_nil),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcov h)) (fun h => .inr (.inl h)),
    ⟨?_, fun op h s hs => (hg' (100 + s) (by omega)).trans (hop op h s hs), ?_, fun _ => hbw⟩⟩
  · -- `TABLES`' bytes are region 8's
    have hin : InRange (addrOf gPowTablesLabel) 56 a := h
    unfold NoWrap at hnwT
    rw [inRange_iff hnwT] at hin
    refine ⟨(8, 0, 56), List.mem_singleton_self _, g 23, 56, hb8, ?_, ?_⟩
    · show (g 23).toNat + 0 ≤ a.toNat
      rw [h23]; omega
    · show a.toNat < (g 23).toNat + 56
      rw [h23]; omega
  · -- the instruction's state after the call
    have hblk : (g 31, 128 * r.prog.length) ∈ σ.live := (how.2 _ (List.mem_singleton_self _)).2.1
    have hnwb := (hrt.2.1.1.2.2 _ hblk).2.1
    refine core_ghosts hcore (fun q hq1 hq2 => hg' q (by omega))
      (rtIn_after hk0 hdf2 hrt hkl hnl how hnf hpost.2.1 hpost.2.2.1 hpost.2.2.2.2.2 hownW hkl'
        (fun b hb hs => ⟨(hnl' b hb hs).resolve_left (by simp), hprov' b hb hs⟩) htab'
        (fun b hb => by rw [hgb]; exact hb) (fun b hb => by rw [hgb]; exact hnt b hb))
      (words_after hpost.2.2.2.1 hrt.2.1.1 hblk
        (fun o ho hsc => regOk_not_scratch hpre hS hnf hrsp1 (.inr (.inr ⟨_, hblk, o, ho, rfl⟩)) hsc)
        (fun o ho => not_inRange_of_apart hnwb hnwT (htok.2.2.2.2.1 _ hblk) ho)
        (by rw [Array.length_toList, size_stackedUpTo]; omega) hws)
  · intro op hop' q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [show 80 + (x - 80) = x by omega, gC_rax, htup op hop']
      apply BitVec.eq_of_toNat_eq
      rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hrax]; exact BitVec.isLt _)]
    · by_cases hqx : 80 + q = x
      · have : q = x - 80 := by omega
        subst this
        rw [show 80 + (x - 80) = x by omega, gC_rax, htup op hop']
        apply BitVec.eq_of_toNat_eq
        rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hrax]; exact BitVec.isLt _)]
      · rw [hg' _ hqx]
        exact htp op hop' q hq

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
