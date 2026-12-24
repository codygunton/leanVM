module

public import ProverX64V3Clmul.Shim.Start.FGKitG
public import ProverX64V3Clmul.Shim.Start.FGChecks
public import ProverX64V3Clmul.Shim.Start.Err

/-!
# `start`'s phase G: a stream's failures (`dropS`, `err639`, `freeName` to `errWit`)

A stream's failure drops what it built: its `Vec<Vec<F192>>` (`dropS`, `.LBB19_113`, the pin's
`drop_glue::<Vec<Vec<F192>>>`), then its name's buffer (`err639` tests the capacity, `freeName`
frees it), and reaches `errWit` with the witness's blocks alone: `GFail c g d []`, which
`errWit_of_gfail` (`Shim/Start/FGKitG.lean`) turns into `PErrWit`.

- `F192VecVecDropSpecH`: the columns' drop's contract with the hole left alone (decision 11);
- `innerBlocks_congr`: the columns' buffers in memory that agrees on their headers;
- `err639_errWit`, `err639_freeName`: the name's capacity `0` or not;
- `freeName_step`, `dropS_step`, `err639_step`: the three cuts' walks.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree vecVecFree vecVecReads VecOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-- **The columns' drop's contract with the hole left alone**: `F192VecVecDropSpec`'s
(`GlueSpec`), and `HoleKept` (decision 11; owed by the drop glue's proof, from `free`'s). -/
def F192VecVecDropSpecH [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! ProverX64V3Clmul.Field.Gf264x3F192Vec.entryLabel)
    (fun m ↦ DropGlue.VecOk m.dmem (reg m .rdi) ∧
      ProverX64V3Clmul.DropGlue.GluePre rt S σ [(reg m .rdi, 24)] (vecVecFree m.dmem (reg m .rdi))
        (vecVecReads m.dmem (reg m .rdi)) bl m)
    (fun m m' ↦ ProverX64V3Clmul.DropGlue.GluePost rt S σ bl m m' ∧ HoleKept m m')

/-- **The columns' buffers in memory that agrees on their headers.** -/
theorem innerBlocks_congr {d d' : DataMem} {v : BitVec 64} {n : Nat} (hag : AgreeAt d d' v (24 * n)) :
    innerBlocks d' v 0 n = innerBlocks d v 0 n := by
  unfold innerBlocks
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj := List.mem_range'.mp hj
  have hag' := hag.shift (o := 24 * j) (m := 24) (by omega)
  rw [hag'.field (k := 0) (by omega), hag'.field (k := 1) (by omega)]

/-- **A failure's facts in memory with the same bytes.** -/
theorem GFail.of_dmem [Kraken.Labels] {c : SC} {g : Nat → BitVec 64} {d d' : MachineData}
    {more : List HeapBlock} (hF : GFail c g d more) (he : d'.dmem = d.dmem)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more) d') : GFail c g d' more := by
  obtain ⟨o, s, w, hlead, h29, hlt, -, hok, hW⟩ := hF
  rw [← he] at hok hW hb
  exact ⟨o, s, w, hlead, h29, hlt, hb, hok, hW⟩

section
variable [Host] {c : SC}

/-- **The name's capacity `0`**: nothing to free, `errWit`. -/
theorem err639_errWit (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c err639 (PErr639 c) g s) {s1 : MachineState}
    (hm : Match (err639.envAt c.k g s.data) wErr639.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 89) (.lit 0)).eval (err639.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errWit.i)) :
    AtS c errWit (PErrWit c) (gOf σErr6390_errWit (err639.envAt c.k g s.data)) s1 := by
  obtain ⟨hF, -⟩ := hA.p
  have henv : (err639.envAt c.k g s.data).vars = g := rfl
  have hid : gOf σErr6390_errWit (err639.envAt c.k g s.data) = g := gOf_id (by decide) henv
  have h89 : g 89 = 0#64 := ghost_eq0 hc
  obtain ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ := hF
  rw [vecBlock_zero h89, List.append_nil] at hb
  obtain ⟨hok', hlim, hcv⟩ := ckErr6390_errWit
  refine errWit_of_gfail (edge_step h rfl hA hb hm hpc (B := errWit) (P' := fun g d ↦ GFail c g d [])
    (σs := σErr6390_errWit) (p := 6) (lim := []) hok' hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_)
  have hdm := dmem_nil hsame
  rw [hid]
  exact GFail.of_dmem ⟨o, sv, w, hlead, h29, hlt, by simpa only [List.append_nil] using hb, hok, hW⟩
    hdm (by simpa only [List.append_nil] using hb1)

/-- **The name's capacity not `0`**: its buffer to free, `freeName`. -/
theorem err639_freeName (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c err639 (PErr639 c) g s) {s1 : MachineState}
    (hm : Match (err639.envAt c.k g s.data) wErr639.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 89) (.lit 0)).eval (err639.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + freeName.i)) :
    AtS c freeName (PFreeName c) (gOf σErr6390_freeName (err639.envAt c.k g s.data)) s1 := by
  obtain ⟨hF, -⟩ := hA.p
  have henv : (err639.envAt c.k g s.data).vars = g := rfl
  have hid : gOf σErr6390_freeName (err639.envAt c.k g s.data) = g := gOf_id (by decide) henv
  have h89 : g 89 ≠ 0#64 := ghost_ne0 hc
  obtain ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ := hF
  obtain ⟨hok', hlim, hcv⟩ := ckErr6390_freeName
  refine edge_step h rfl hA hb hm hpc (B := freeName) (P' := PFreeName c)
    (σs := σErr6390_freeName) (p := 6) (lim := []) hok' hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  rw [hid]
  exact ⟨GFail.of_dmem ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ (dmem_nil hsame) hb1,
    fun h0 ↦ h89 (BitVec.eq_of_toNat_eq (by simpa using h0))⟩

/-- The hint map's header after a call that keeps the held bytes off its return slot. -/
theorem mapA_held (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d d2 : MachineData}
    (hheld : ∀ a, c.Held a → ¬ InLim (A.envAt c.k g d) [(0, 0, 8)] a →
      d2.dmem.get? a = d.dmem.get? a) :
    AgreeAt d.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
  show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
    d.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
  rw [ProverAsm.Model.End.Repr.addr_add]
  exact hheld _ (held_frame h (by simp only [slot, fsz]; omega))
    (frame_not_ret h hrs hfx (by simp only [slot]; omega) (by simp only [slot, fsz]; omega))

/-- **`freeName`**: the name's buffer freed, `errWit`. -/
theorem freeName_step (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S)
    {Q : MachineState → Prop}
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c freeName (PFreeName c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩, h89⟩ := hA.p
  have h89' : g 89 ≠ 0#64 := fun h0 ↦ h89 (by rw [h0]; rfl)
  rw [vecBlock_ne h89'] at hb
  have hrs : freeName.rs.take 6 = baseRs := rfl
  have henv : (freeName.envAt c.k g s.data).vars = g := rfl
  obtain ⟨hok', hlim, hcv, hrsp0, hrdi0⟩ := ckFreeName0_errWit
  refine At2.walk hp hA wFreeName ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : reg s1.data .rdi = g 90 := hm.regs .rdi (.var 90) hrdi0
  have hnd : (nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ [(g 90, 1 * (g 89).toNat)]).Nodup :=
    let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := errWit) rfl (lim := [(0, 0, 8)])
    (callOk2_ww hok') hlim hrsp0 hok' hcv (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := [(g 90, 1 * (g 89).toNat)])
    (P' := fun g d ↦ GFail c g d [])
    (fun b hb ↦ List.mem_append_right _ hb) (hnd.sublist (List.sublist_append_left _ _))
    (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦ List.disjoint_of_nodup_append hnd hb hb'⟩)
    (hfree · _) (fun σ hn ht hpre hdf _ _ _ ↦ free_gives hn ht hpre hdf
      (List.mem_append_right _ List.mem_cons_self) hrdi)
    fun s2 hb2 hkeep hheld ↦ ?_).bind fun s2 h2 ↦ kWit _ s2 (errWit_of_gfail h2)
  rw [gOf_id (by decide) henv]
  refine GFail.frame (d := s.data) ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ (fun b hb' j hj ↦ ?_)
    (mapA_held h hrs hA.fixed hheld) (by simpa only [List.append_nil] using hb2)
  have hbX : b ∈ nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat := by
    simp only [List.mem_append] at hb' ⊢
    tauto
  exact hkeep b (List.mem_append_left _ hbX) (fun hG ↦ List.disjoint_of_nodup_append hnd hbX hG) j hj


/-- **`err639`**: the name's capacity `0` to `errWit`, else `freeName`. -/
theorem err639_step (h : SHyp c) (hp : Placed code c.k) (hfree : FreeSpec c.rt c.S)
    {Q : MachineState → Prop}
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c err639 (PErr639 c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  exact At2.walk hp hA wErr639 ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kWit _ s1 (err639_errWit h hA hm hc.1 hpc),
      fun s1 ⟨hm, hc, hpc⟩ ↦ freeName_step h hp hfree kWit _ s1 (err639_freeName h hA hm hc.1 hpc),
      trivial⟩

/-- A list `X ++ (V ++ G)` without repeats: a block of `X ++ V` is not one of `G`. -/
theorem not_mem_of_nodup3 {α : Type} {X V G : List α} (hnd : (X ++ (V ++ G)).Nodup) {b : α}
    (hb : b ∈ X ++ V) : b ∉ G := fun hG ↦ by
  rcases List.mem_append.mp hb with hb | hb
  · exact List.disjoint_of_nodup_append hnd hb (List.mem_append_right _ hG)
  · exact List.disjoint_of_nodup_append (List.nodup_append.mp hnd).2.1 hb hG

/-- **`dropS`**: the stream's `Vec<Vec<F192>>` dropped (`F192VecVecDropSpecH`), `err639`. -/
theorem dropS_step (h : SHyp c) (hp : Placed code c.k) (hdrop : F192VecVecDropSpecH c.rt c.S)
    (hfree : FreeSpec c.rt c.S) {Q : MachineState → Prop}
    (kWit : ∀ g s, AtS c errWit (PErrWit c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c dropS (PDropS c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩, h89, h97⟩ := hA.p
  have hrs : dropS.rs.take 6 = baseRs := rfl
  have henv : (dropS.envAt c.k g s.data).vars = g := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  set X := nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
    wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hXd
  set V := vecBlock 1 (g 89).toNat (g 90).toNat with hVd
  set G := innerBlocks s.data.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat
    with hGd
  have hnd : (X ++ (V ++ G)).Nodup := let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  -- The stream's `Vec` at `264(%rsp)`.
  set vA := c.base + BitVec.ofNat 64 272 with hvA
  have hfld : ∀ k, fieldOf s.data.dmem vA k =
      fieldOf s.data.dmem (c.base + BitVec.ofNat 64 (slot (264 + 8 * k))) 0 := fun k ↦ by
    rw [hvA, fieldOf_frame]
    congr 3
    simp only [slot]
    omega
  have f0 : fieldOf s.data.dmem vA 0 = (g 95).toNat := by
    rw [hfld 0]; exact frame_field (A := dropS) rfl hA (X := 264) (by decide) fun _ _ ↦ rfl
  have f1 : fieldOf s.data.dmem vA 1 = (g 96).toNat := by
    rw [hfld 1]; exact frame_field (A := dropS) rfl hA (X := 272) (by decide) fun _ _ ↦ rfl
  have f2 : fieldOf s.data.dmem vA 2 = (g 97).toNat := by
    rw [hfld 2]; exact frame_field (A := dropS) rfl hA (X := 280) (by decide) fun _ _ ↦ rfl
  have hp1 : ptrOf s.data.dmem vA 1 = g 96 := by
    unfold ptrOf; rw [f1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hfree0 : G.map (·.1) = vecVecFree s.data.dmem vA := by
    unfold vecVecFree
    rw [List.map_append, hp1, f2, innerBlocks_fst, ← vecBlock_fst 24 s.data.dmem vA, f0, f1]
  have hreads : ∀ r ∈ vecVecReads s.data.dmem vA, ∃ b ∈ G, Drop.Within r.1 r.2 b.1 b.2 := by
    intro r hr
    unfold vecVecReads at hr
    rw [f2, hp1] at hr
    by_cases h0 : (g 97).toNat = 0
    · simp only [h0, ↓reduceIte] at hr; cases hr
    simp only [h0, ↓reduceIte, List.mem_singleton] at hr
    subst hr
    have hc : (g 95).toNat ≠ 0 := by omega
    refine ⟨(g 96, 24 * (g 95).toNat), List.mem_append_right _ ?_, ⟨Nat.le_refl _, by simp only; omega⟩⟩
    unfold vecBlock
    simp [hc]
  obtain ⟨hok', hlim, hcv, hrsp0, hrdi0⟩ := ckDropS0_err639
  refine At2.walk hp hA wDropS ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : reg s1.data .rdi = vA := leaf_ptr0 rfl hA.fixed hm hrdi0
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := err639) rfl (lim := [(0, 0, 8)])
    (callOk2_ww hok') hlim hrsp0 hok' hcv (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := G) (todo' := X ++ V)
    (fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb))
    (hnd.sublist ((List.sublist_append_left V G).append_left X))
    (fun b hb ↦ ⟨by
      rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (List.mem_append_left _ hb), not_mem_of_nodup3 hnd hb⟩)
    (fun σ ↦ hdrop σ G) (fun σ hn ht hpre hdf hk hrsp hsame ↦ ?_)
    fun s2 hb2 hkeep hheld ↦ ?_).bind fun s2 h2 ↦ err639_step h hp hfree kWit _ s2 h2
  · -- The drop's precondition.
    have hfresh : ∀ b ∈ G, ∀ i < b.2, c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
      (ht.2 b (List.mem_append_right _ (List.mem_append_right _ hb))).2.1 i hi
    have hag24 : AgreeAt s.data.dmem s1.data.dmem vA 24 := fun i hi ↦ by
      rw [hvA, ProverAsm.Model.End.Repr.addr_add]
      exact hsame _ (frame_not_ret h hrs hA.fixed (i := 272 + i) (by omega) (by omega))
    have hagR : ∀ r ∈ vecVecReads s.data.dmem vA, AgreeAt s.data.dmem s1.data.dmem r.1 r.2 := by
      intro r hr i hi
      obtain ⟨b, hb, hw⟩ := hreads r hr
      have hlb := (ht.2 b (List.mem_append_right _ (List.mem_append_right _ hb))).1
      have hnwb := (hn.2.1.2.2 b hlb).2.1
      have hin : InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) := by
        unfold Drop.Within at hw
        unfold NoWrap at hnwb
        rw [inRange_iff hnwb, toNat_add_ofNat _ _ (by omega)]
        omega
      obtain ⟨j, hj, he⟩ := inRange_exists hnwb hin
      rw [he]
      exact hsame _ (fresh_not_lim h hrs hA.fixed (lim := [(0, 0, 8)]) (by decide +kernel)
        (hfresh b hb j hj))
    obtain ⟨hF, hR⟩ := vecVecFree_congr hag24 hagR
    have hOk : DropGlue.VecOk s1.data.dmem vA := by
      unfold DropGlue.VecOk
      rw [hag24.field (k := 2) (by omega), hag24.field (k := 0) (by omega), f0, f2]
      exact h97
    have hlive : ∀ b ∈ G, b ∈ σ.live ∧ 0 < b.2 := fun b hb ↦
      ⟨(ht.2 b (List.mem_append_right _ (List.mem_append_right _ hb))).1,
        (ht.2 b (List.mem_append_right _ (List.mem_append_right _ hb))).2.2.2⟩
    rw [hrdi]
    refine ⟨⟨hOk, hpre, hdf, ?_, ?_, by rw [hF]; exact hfree0,
      (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.1, hlive, ?_,
      by rw [hR]; exact hreads⟩, fun m' ⟨⟨σ', hrp, hlv, hdf'⟩, hH⟩ ↦ ⟨hdf', hH, σ', hrp,
      fun b hb ↦ mem_of_mem_eraseAll (by rw [hlv] at hb; exact hb),
      fun b hb hn ↦ by rw [hlv]; exact KeccakGkr.mem_eraseAll hb hn⟩⟩
    · exact callerObjs_frame h hn hk hrsp fun q hq ↦ ⟨272, 24, by
        simp only [List.mem_singleton] at hq; rw [hq], by omega, by omega, by omega⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact gotApart_frame h (o := 272) (by omega) (by omega)
    · intro b hb i hi
      have hf := hfresh b hb i hi
      refine ⟨fun q hq hin ↦ ?_, fun hs ↦ scratchRet_not_fresh h hrsp hs hf⟩
      simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨j, hj, he⟩ := inRange_exists (show NoWrap vA 24 by
        rw [hvA]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hin
      rw [hvA, ProverAsm.Model.End.Repr.addr_add] at he
      exact (held_frame h (show 272 + j < fsz + 8 by omega)).not_fresh (he ▸ hf)
  · -- `err639`'s facts after the drop.
    rw [gOf_id (by decide) henv]
    refine ⟨GFail.frame (d := s.data) ⟨o, sv, w, hlead, h29, hlt, hb, hok, hW⟩ (fun b hb' j hj ↦ ?_)
      (mapA_held h hrs hA.fixed hheld) ?_, h89⟩
    · have hbX : b ∈ X := by
        rw [hXd]
        simp only [List.mem_append] at hb' ⊢
        tauto
      exact hkeep b (List.mem_append_left _ hbX)
        (not_mem_of_nodup3 hnd (List.mem_append_left _ hbX)) j hj
    · rw [← hXd]; exact hb2

end

end

end ProverX64V3Clmul.Shim.Start
