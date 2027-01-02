module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Kit
public import ProverAsm.Runtime.X64.CallRule

/-!
# `segments::run`'s serial part (x86-64): its calls

- `Px.call`: a call that writes the frame's ranges `clim` for its caller, gives the runtime nothing and hands out the
  blocks `nb`; the blocks taken before keep their bytes; `Px.alloc`: an allocator's;
- `Px.free`: `free` of a block taken since the start.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim leaf_rsp base_ro)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of baseG_of_low apart_base wrs_eq)
open ProverAsm.Commit.X64 (not_inRange_of_apart')

public section

variable [Host] {fx : Nat → Bool} {X : Px fx} {xb nb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {A B : Cut2}

/-- **After a call's leaf** `S`, which writes the frame's ranges `lim`: `Since`, RSP, the direction flag. -/
theorem Px.leaf (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hF : FrLim lim) :
    (∃ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st1.data.dmem) ∧ rspOf st1.data = X.c.R - 8#64 ∧
      st1.data.df = false ∧ Kept st.data.dmem st1.data.dmem := by
  obtain ⟨hgs, hdf, ⟨σ, hS⟩, -⟩ := hA.p
  have hR0 : (A.regions g)[0]? = some (X.c.R - 8#64, 2456) := (base_get (hgs.base hX) hA0 (by decide)).trans rfl
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) := hR0
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  exact ⟨⟨σ, hS.write hk (hm.sameOutside_within hA.wf hw) fun p hp ↦ .inl (Merge.frameLim_scratch hS.sofar h0
    (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hp)⟩, leaf_rsp hR0 hm hrsp, hm.df.trans hdf, hk⟩

/-- **The blocks taken since keep their bytes** at such a leaf. -/
theorem Px.leaf_keep (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    {S : SState} (hm : Match (A.envAt X.c.k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hF : FrLim lim) {y : Region} (hy : y ∈ xb) {q : BitVec 64}
    (hq : InRange y.1 y.2 q) : st1.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, -⟩ := hA.p
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) :=
    (base_get (hgs.base hX) hA0 (by decide)).trans rfl
  exact hm.sameOutside_within hA.wf hw q fun hl ↦ (hS.sofar.live_safe (hS.live hy) hq).2 (scratchRet_of_scratch
    (Merge.frameLim_scratch hS.sofar h0 (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hl))

/-- **The regions of a template at a call** are neither the runtime's nor on the callee's stack. -/
theorem Px.call_off (hX : X.Ok) {σ : RtState} {m : MachineData}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ m.dmem) (hrsp : rspOf m = X.c.R - 8#64) (hg : BaseG X.c X.it g)
    {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (hAw : ∀ q ∈ ws0, ∃ b ∈ xb ++ (X.bl ++ X.own), ∀ j < q.2, InRange b.1 b.2 (g q.1 + BitVec.ofNat 64 j))
    {r : Nat} {b : BitVec 64} {k : Nat} (hr : (A.regions g)[r]? = some (b, k)) {j : Nat} (hj : j < k) :
    ¬ (σ.own (b + BitVec.ofNat 64 j) ∨ scratch m (X.c.S + walkFrame) (b + BitVec.ofNat 64 j)) := by
  have hL := hX.layout
  have hso := hS.sofar
  have hr' := hr
  rw [regions_of hg hA0] at hr'
  by_cases hw : r ∈ wIdx
  · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt r hw)] at hr'
    have hno := not_out_of_wIdx hw hr' hj
    exact fun h ↦ h.elim (fun h ↦ hno (hso.out_of_own h)) fun h ↦ hno (hso.out_of_calleeScratch hL hrsp h)
  · have key : ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ scratchRet X.c.m0 (X.c.S + segRunFrame) (b + BitVec.ofNat 64 j) := by
      rcases Nat.lt_or_ge r 13 with h13 | h13
      · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact h13)] at hr'
        exact base_ro hL hso (hS.runEnv hL hX.sofar hX.env) hr' hw hj
      · rw [List.getElem?_append_right (by rw [baseRegions_length]; exact h13), baseRegions_length,
          List.getElem?_map] at hr'
        obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        obtain ⟨y, hy, hin⟩ := hAw q (List.mem_of_getElem? hq)
        have hs := hso.live_safe (hso.live_of_lv hy) (hin j hj)
        exact ⟨hs.1.1, hs.2⟩
    exact fun h ↦ h.elim key.1 fun h ↦ key.2 (scratchRet_of_scratch (scratch_callee hrsp h))

/-- The bounds of a template without windows. -/
theorem Px.bounds0 (hX : X.Ok) {g' : Nat → BitVec 64} (hg' : BaseG X.c X.it g') (hrs : B.rs = baseRs)
    {bd : List (Sym × Nat)} (hbd : B.bounds = spillAligned ++ bd) (hfa : ∀ q ∈ bd, FrAlign q) (m : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt X.c.k g' m)).toNat < q.2 := fun q hq ↦ by
  have hB : ∀ r < 13, (B.envAt X.c.k g' m).regions[r]? = (Top.baseRegions X.c)[r]? := fun r hr ↦
    base_get hg' (ws := []) (by rw [hrs, List.append_nil]) hr
  rw [hbd] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact spill_ok hg' hX.layout ((hB 0 (by decide)).trans rfl) ((hB 10 (by decide)).trans rfl)
      ((hB 11 (by decide)).trans rfl) q hq
  · exact frAlign_ok hX.layout hg' ((hB 0 (by decide)).trans rfl) (hfa q hq)

/-- **A call between two templates**, the second without windows. -/
theorem Px.call (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (hAw : ∀ q ∈ ws0, ∃ b ∈ xb ++ (X.bl ++ X.own), ∀ j < q.2, InRange b.1 b.2 (g q.1 + BitVec.ofNat 64 j))
    (hrs : B.rs = baseRs) (hal : B.aliases = []) {bd : List (Sym × Nat)}
    (hbd : B.bounds = spillAligned ++ bd) (hfa : ∀ q ∈ bd, FrAlign q) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) {l : Label}
    (hpc : Stop.Ok (A.envAt X.c.k g st.data) X.c.k st1 (.call l B.i)) {σs : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM lim clim : List (Nat × Nat × Nat)} (hσ : σFree fx σs = true)
    (hex : exFree fx (exOf res resM) = true) (hok : callOk2 σs res resM A B 13 S lim clim [] = true)
    (hcv : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true) (hF : FrLim lim) (hC : FrLim clim)
    {Stp : MachineState → Prop} {Qc : RtState → MachineData → Prop}
    (hrun : ∀ σ, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st1.data.dmem → rspOf st1.data = X.c.R - 8#64 →
      st1.data.df = false → Eventually (step1 Host.exe) (fun s ↦
        (s.pc = retOf st1.data ∧ rspOf s.data = rspOf st1.data + 8#64 ∧ Qc σ s.data) ∨ Stp s)
        ⟨st1.data, Kraken.label! l⟩)
    {Q' : List Region → (Nat → BitVec 64) → DataMem → Prop}
    (hpost : ∀ σ m2, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ st1.data.dmem → Qc σ m2 →
      ∃ (σ' : RtState) (nb : List Region) (G : BitVec 64 → Prop),
        RtPost X.c.rt (X.c.S + walkFrame) σ σ' G st1.data m2 ∧
        (∀ q, G q → InLim (A.envAt X.c.k g st.data) clim q) ∧
        (∀ q, σ'.own q → σ.own q ∨ (st1.data.dmem.get? q).isNone) ∧ HoleKept st1.data m2 ∧ nb.Nodup ∧
        (∀ b ∈ nb, Handed (X.c.S + walkFrame) σ σ' (fun _ ↦ False) st1.data m2 b.1 b.2) ∧
        (∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live) ∧ m2.df = false ∧
        (Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 (nb ++ xb) σ' m2.dmem →
          (∀ y ∈ xb, ∀ q, InRange y.1 y.2 q → m2.dmem.get? q = st.data.dmem.get? q) →
          Q' nb (gC σs res resM (A.envAt X.c.k g st.data) m2) m2.dmem)) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ nb, X.At B (nb ++ xb) (Q' nb)
      (gC σs res resM (A.envAt X.c.k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  have hL := hX.layout
  have hgs := hA.p.1
  have hg := hgs.base hX
  obtain ⟨⟨σ, hS⟩, hrsp1, hdf1, hk1⟩ := Px.leaf hX hA hA0 hm hrsp (callOk2_writes hok) hF
  have hso1 := hS.sofar
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) := (base_get hg hA0 (by decide)).trans rfl
  refine (At2.callS (Stp := Stp) (B := B) (H' := NoH) (P' := fun g m ↦ ∃ nb, X.In (nb ++ xb) (Q' nb) g m) hA hm hpc
    (Pc := fun m ↦ m = st1.data) (Qc := fun _ m2 ↦ Qc σ m2) (fun m e ↦ e ▸ hrun σ hS hrsp1 hdf1) rfl rfl
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (X.c.S + walkFrame) a ∨ (st1.data.dmem.get? a).isNone) hok
    fun st2 hq ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ by
      obtain ⟨nb, hp⟩ := h.p
      exact ⟨nb, { h with p := hp }⟩
  obtain ⟨σ', nb, G, hrt, hG, hgift, hhole, hnd, hnb, hlive, hdf2, hq'⟩ := hpost σ st2.data hS hq
  have hgs' := gSame_gC (E := A.envAt X.c.k g st.data) hgs hσ hex (fun _ ↦ rfl) st2.data
  have hS2 := hS.call hX.table0 (fun q hq ↦ scratch_callee hrsp1 hq) (fun q hq ↦ Merge.frameLim_scratch hso1 h0
    (fun q hq ↦ ⟨(hC q hq).1, by have := (hC q hq).2; omega⟩) (hG q hq)) hrt hgift hhole hnd hnb hlive
  have hkeep : ∀ y ∈ xb, ∀ q, InRange y.1 y.2 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun y hy q hq ↦ by
    have hs := hso1.live_safe (hS.live hy) hq
    refine (hrt.2.2.2.1 q fun h ↦ ?_).trans ?_
    · rcases h with h | h | h | h
      · exact hs.1.1 h
      · exact hs.2 (scratchRet_of_scratch (scratch_callee hrsp1 h))
      · exact hs.2 (scratchRet_of_scratch (Merge.frameLim_scratch hso1 h0
          (fun q hq ↦ ⟨(hC q hq).1, by have := (hC q hq).2; omega⟩) (hG q h)))
      · exact isSome_isNone hs.1.2 h
    · refine hm.sameOutside_within hA.wf (callOk2_writes hok) q fun hl' ↦ hs.2 (scratchRet_of_scratch
        (Merge.frameLim_scratch hso1 h0 (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hl'))
  refine ⟨CallEff.of_rt_in hrt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) hG
      (fun r b k hr j hj ↦ hk1 _ (hA.wf.mapped r b k hr j hj))
      fun r b k hr j hj ↦ Px.call_off hX hS hrsp1 hg hA0 hAw hr hj,
    (fun q hq ↦ by cases hq), fresh2_none (by rw [hrs]; exact Nat.le_refl _), (fun q hq ↦ by rw [hal] at hq; cases hq),
    Px.bounds0 hX (hgs'.base hX) hrs hbd hfa st2.data, fun a h ↦ ?_, nb, hgs', hdf2, ⟨σ', hS2⟩, hq' hS2 hkeep⟩
  exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv (fun _ h ↦ h) a h).elim .inl
    fun h ↦ .inr (.inl h)

omit [Host] in
/-- **A callee that writes only its stack** leaves the runtime as it was. -/
theorem quiet_ret [Host] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData} (hpre : RtPre rt S σ m)
    (hs : SameOutside m.dmem m'.dmem (scratch m S)) (hsv : NativeRustcX64.Saved m m') :
    RtPost rt S σ σ (fun _ ↦ False) m m' ∧ HoleKept m m' := by
  obtain ⟨hst, hinv, hla, hsr, hgs, hgo⟩ := hpre
  refine ⟨⟨⟨hsv.1, ProverAsm.Runtime.Kept.off hsv.2⟩, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦
      hsr p (scratchRet_of_scratch h) hp, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hsv.2,
    fun p hp ↦ hs p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs fun l hl i hi h ↦ hgo l hl i hi (scratchRet_of_scratch h),
    ⟨rfl, rfl⟩⟩, HoleKept.of_sameOutside hs fun p hp ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  exact hst.2.2 i (by omega)

/-- **What an allocator's call gives**: null, no block and the refusal, or the block of `n` bytes at the result. -/
@[expose] def Got [Host] (q : BitVec 64) (n : Nat) (nb : List Region) : Prop :=
  (q = 0#64 ∧ nb = [] ∧ Host.refuses) ∨ (q ≠ 0#64 ∧ nb = [(q, n)])

/-- **An allocator's call**: RAX, the ghost `j`, is null or a new block of `n` bytes, with the facts `Z`. -/
theorem Px.alloc (hX : X.Ok) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (hAw : ∀ q ∈ ws0, ∃ b ∈ xb ++ (X.bl ++ X.own), ∀ j < q.2, InRange b.1 b.2 (g q.1 + BitVec.ofNat 64 j))
    (hrs : B.rs = baseRs) (hal : B.aliases = []) {bd : List (Sym × Nat)}
    (hbd : B.bounds = spillAligned ++ bd) (hfa : ∀ q ∈ bd, FrAlign q) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) {l : Label}
    (hpc : Stop.Ok (A.envAt X.c.k g st.data) X.c.k st1 (.call l B.i)) {σs : List (Nat × Sym)} {j : Nat}
    {lim : List (Nat × Nat × Nat)} (hσ : σFree fx σs = true) (hj : exFree fx (exOf [(Reg64.rax, j)] []) = true)
    (hok : callOk2 σs [(.rax, j)] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σs (exOf [(.rax, j)] []) A B) = true) (hF : FrLim lim) {n : Nat}
    {al : BitVec 64 → Prop} {Z : MachineData → Prop}
    (hrun : ∀ σ, RtPre X.c.rt (X.c.S + walkFrame) σ st1.data → CallRule st1.data →
      Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf st1.data ∧ rspOf s.data = rspOf st1.data + 8#64 ∧
        (∃ σ', Allocated X.c.rt (X.c.S + walkFrame) σ σ' st1.data s.data (reg s.data .rax) n al Host.refuses) ∧ Z s.data ∧
          s.data.df = false) ⟨st1.data, Kraken.label! l⟩)
    {Q' : List Region → (Nat → BitVec 64) → DataMem → Prop}
    (hpost : ∀ σ' m2 nb, Got (reg m2 .rax) n nb → Z m2 → (reg m2 .rax ≠ 0 → al (reg m2 .rax)) →
      Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 (nb ++ xb) σ' m2.dmem →
      (∀ y ∈ xb, ∀ q, InRange y.1 y.2 q → m2.dmem.get? q = st.data.dmem.get? q) →
      gC σs [(.rax, j)] [] (A.envAt X.c.k g st.data) m2 j = reg m2 .rax →
      Q' nb (gC σs [(.rax, j)] [] (A.envAt X.c.k g st.data) m2) m2.dmem) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ nb, X.At B (nb ++ xb) (Q' nb)
      (gC σs [(.rax, j)] [] (A.envAt X.c.k g st.data) st2.data) st2) st1 := by
  refine (Px.call hX hA hA0 hAw hrs hal hbd hfa hm hrsp hpc hσ hj hok hcv hF (fun q hq ↦ absurd hq List.not_mem_nil)
    (Stp := fun _ ↦ False) (Q' := Q')
    (Qc := fun σ m2 ↦ (∃ σ', Allocated X.c.rt (X.c.S + walkFrame) σ σ' st1.data m2 (reg m2 .rax) n al Host.refuses) ∧ Z m2 ∧
      m2.df = false)
    (fun σ hS h1 h2 ↦ (hrun σ (hS.sofar.rtPre_callee h1) (hS.sofar.callRule hX.layout h1 h2)).mono fun s h ↦ .inl h)
    fun σ m2 hS ⟨⟨σ', hrt, hc, hh⟩, hZ, hdf⟩ ↦ ?_).mono fun st2 h ↦ h.elim id False.elim
  have ej : gC σs [(.rax, j)] [] (A.envAt X.c.k g st.data) m2 j = reg m2 .rax := by
    have hf : [(Reg64.rax, j)].find? (fun q ↦ q.2 == j) = some (Reg64.rax, j) := by simp
    unfold gC
    rw [hf]
  have hgift : ∀ q, σ'.own q → σ.own q ∨ (st1.data.dmem.get? q).isNone := fun q hq ↦
    (hrt.2.2.2.2.1 q hq).imp_right fun h ↦ h.elim id False.elim
  rcases hc with ⟨h0, hl, hw⟩ | ⟨h0, hH, ha, hl⟩
  · exact ⟨σ', [], _, hrt, fun _ h ↦ False.elim h, hgift, hh, List.nodup_nil, fun b hb ↦ absurd hb List.not_mem_nil,
      fun x ↦ by rw [hl]; simp, hdf, fun hS2 hk ↦ hpost σ' m2 [] (.inl ⟨h0, rfl, hw⟩) hZ (fun h ↦ absurd h0 h) hS2 hk ej⟩
  · exact ⟨σ', [(reg m2 .rax, n)], _, hrt, fun _ h ↦ False.elim h, hgift, hh, List.nodup_singleton _,
      fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact hH, fun x ↦ by rw [hl, List.mem_cons, List.mem_singleton],
      hdf, fun hS2 hk ↦ hpost σ' m2 _ (.inr ⟨h0, rfl⟩) hZ (fun _ ↦ ha) hS2 hk ej⟩

/-- **`free` of the block `b` taken since the start**, `xb'` the others. -/
theorem Px.free (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (hA : X.At A xb Q g st) (hA0 : A.rs = baseRs)
    (hrs : B.rs = baseRs) (hal : B.aliases = []) {bd : List (Sym × Nat)}
    (hbd : B.bounds = spillAligned ++ bd) (hfa : ∀ q ∈ bd, FrAlign q) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hpc : Stop.Ok (A.envAt X.c.k g st.data) X.c.k st1 (.call "free" B.i)) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hσ : σFree fx σs = true) (hok : callOk2 σs [] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σs (exOf [] []) A B) = true) (hF : FrLim lim) {b : Region}
    {xb' : List Region} (hb : b ∈ xb) (hrdi : reg st1.data .rdi = b.1) (hnd : xb'.Nodup)
    (hx : ∀ x, x ∈ xb' ↔ x ∈ xb ∧ x ≠ b) {Q' : (Nat → BitVec 64) → DataMem → Prop}
    (hpost : ∀ σ' m2, Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb' σ' m2.dmem →
      (∀ y ∈ xb', ∀ q, InRange y.1 y.2 q → m2.dmem.get? q = st.data.dmem.get? q) →
      Q' (gC σs [] [] (A.envAt X.c.k g st.data) m2) m2.dmem) :
    Eventually (step1 Host.exe) (fun st2 ↦ X.At B xb' Q' (gC σs [] [] (A.envAt X.c.k g st.data) st2.data) st2) st1 := by
  have hL := hX.layout
  have hgs := hA.p.1
  have hg := hgs.base hX
  have hA0' : A.rs = baseRs ++ [] := by rw [hA0, List.append_nil]
  obtain ⟨⟨σ, hS⟩, hrsp1, hdf1, hk1⟩ := Px.leaf hX hA hA0' hm hrsp (callOk2_writes hok) hF
  have hso1 := hS.sofar
  have hbl := hS.live hb
  have hbm := hso1.apart.2.2 b hbl
  have h0 : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) := (base_get hg hA0' (by decide)).trans rfl
  have hbn : b ∉ X.bl ++ X.own := fun h ↦ hS.new b hb (hX.sofar.live_of_lv h)
  have hPc : FreePre X.c.rt (X.c.S + walkFrame) σ b.2 st1.data ∧ CallRule st1.data := by
    refine ⟨⟨hso1.rtPre_callee hrsp1, .inr ?_⟩, hso1.callRule hL hrsp1 hdf1⟩
    rw [hrdi]
    exact ⟨hbl, hbm.1, hbm.2.1, fun i hi hs ↦ (hso1.live_safe hbl (inRange_off0 hi)).2
      (scratchRet_of_scratch (X.c.call_scratch (X.c.callStk_of_scratchRet hrsp1 hs)))⟩
  refine (At2.callS (Stp := fun _ ↦ False) (B := B) (H' := NoH) (P' := X.In xb' Q') hA hm hpc
    (Pc := fun m ↦ FreePre X.c.rt (X.c.S + walkFrame) σ b.2 m ∧ CallRule m)
    (Qc := fun m m' ↦ FreePost X.c.rt (X.c.S + walkFrame) σ b.2 m m' ∧ m'.df = false) (fun m hm' ↦ (hfree σ b.2 m hm').mono fun s h ↦ .inl h) hPc rfl
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (X.c.S + walkFrame) a ∨ InRange b.1 b.2 a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 ⟨⟨σ', hc, hh⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ h.elim id False.elim
  rcases hc with ⟨h0', -⟩ | ⟨-, hrt, hl⟩
  · exact absurd (hrdi.symm.trans h0') hbm.2.2.1
  rw [hrdi] at hrt hl
  have hgs' := gSame_gC (E := A.envAt X.c.k g st.data) hgs (res := []) (resM := []) hσ rfl (fun _ ↦ rfl) st2.data
  have hsc : ∀ q, scratch st1.data (X.c.S + walkFrame) q → scratch X.c.m0 (X.c.S + segRunFrame) q := fun q hq ↦
    scratch_callee hrsp1 hq
  have hS2 := hS.free hL (hS.runEnv hL hX.sofar hX.env) hb hsc hrt hl hh hnd hx hbn
  refine ⟨CallEff.of_rt_free hrt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha))
      (fun _ ha ↦ hso1.lv_rel hL (List.mem_append_left _ hb) ha)
      (fun r b k hr j hj ↦ hk1 _ (hA.wf.mapped r b k hr j hj)) fun r y k hr j hj h ↦ ?_,
    (fun q hq ↦ by cases hq), fresh2_none (by rw [hrs]; exact Nat.le_refl _), (fun q hq ↦ by rw [hal] at hq; cases hq),
    Px.bounds0 hX (hgs'.base hX) hrs hbd hfa st2.data, fun a h ↦ ?_, hgs', hdf2, ⟨σ', hS2⟩,
    hpost σ' st2.data hS2 fun y hy q hq ↦ ?_⟩
  · -- the template's regions are none of the block's bytes
    have hoff := Px.call_off hX hS hrsp1 hg hA0' (fun q hq ↦ absurd hq List.not_mem_nil) hr hj
    rcases h with h | h | h
    · exact hoff (.inl h)
    · exact hoff (.inr h)
    · have hr' : (Top.baseRegions X.c)[r]? = some (y, k) := by
        have hl : r < (A.regions g).length := (List.getElem?_eq_some_iff.mp hr).1
        rw [regions_of hg hA0', List.map_nil, List.append_nil, baseRegions_length] at hl
        exact (base_get hg hA0' hl).symm.trans hr
      have hm' := List.mem_of_getElem? hr'
      exact not_inRange_of_apart' (apart_base hL hso1 (List.mem_append_left _ hb) hbl hbm.2.2.2.2.1
        (wrs_live hL hso1 hbl) _ hm') hbm.2.1 (hL.noWrap _ hm') h (inRange_off0 hj)
  · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv (fun _ h ↦ h) a h).elim .inl
      fun h ↦ .inr (.inl h)
  · -- the other blocks keep their bytes
    obtain ⟨hy1, hy2⟩ := (hx y).1 hy
    have hyl := hS.live hy1
    have hs := hso1.live_safe hyl hq
    refine (hrt.2.2.2.1 q fun h ↦ ?_).trans ?_
    · rcases h with h | h | h | h
      · exact hs.1.1 h
      · exact hs.2 (scratchRet_of_scratch (hsc q h))
      · exact not_inRange_of_apart' (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hso1.apart.2.1 hyl hbl hy2)
          (hso1.apart.2.2 y hyl).2.1 hbm.2.1 hq h
      · exact isSome_isNone hs.1.2 h
    · refine hm.sameOutside_within hA.wf (callOk2_writes hok) q fun hl' ↦ hs.2 (scratchRet_of_scratch
        (Merge.frameLim_scratch hso1 h0 (fun q hq ↦ ⟨(hF q hq).1, by have := (hF q hq).2; omega⟩) hl'))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
