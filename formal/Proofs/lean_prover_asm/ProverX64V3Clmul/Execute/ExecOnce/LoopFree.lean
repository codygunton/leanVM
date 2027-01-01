module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopHead
public import ProverX64V3Clmul.Execute.ExecOnce.Walks5
public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): `free` in the parts' loop

- `held_free`: `free` of the block `X` keeps the bytes of the other blocks and of the entry's areas (`Held`);
- `free_ret`: a leaf that calls `free` on `X`, between two cuts without a window: at the return the function's blocks
  are `bl`, and a memory fact `M'` that only they need holds. The loop's four sites have this form (835, 841, 861) and
  so has the drop's last (925);
- `c861_step`: 861 to 800, a part without names: its names' buffer freed if it has one, no global id (`PIds`).

A block of `bl` is not `X` (`hnd`): `RtNow` does not say that the function's blocks are distinct, so the loop's
invariant has to.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- **At 800**: the global ids of the part's `n` names in their buffer (ghost 72, `4` for none), `n` at ghost 74. -/
structure PIds [Kraken.Labels] (c : Call) (g0 g1 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop)
    (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 (hsBlk part.1.length (g 72) ++ bl) M g d where
  hdr : PartG g1 h part g
  buf : part.1.length = 0 → g 72 = 4#64
  len : g 74 = BitVec.ofNat 64 part.1.length

end

public section

theorem PartG.of_keep {g1 g g' : Nat → BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hG : PartG g1 h part g) (h1 : ∀ j < 72, g' j = g j) (h85 : g' 85 = g 85) (h86 : g' 86 = g 86)
    (h87 : g' 87 = g 87) (h88 : g' 88 = g 88) (h89 : g' 89 = g 89) : PartG g1 h part g' where
  keep := fun j hj hj' ↦ (h1 j hj).trans (hG.keep j hj hj')
  prnt := (h1 67 (by decide)).trans hG.prnt
  nLen := h85.trans hG.nLen
  nPtr := h86.trans hG.nPtr
  iCap := h87.trans hG.iCap
  iPtr := h88.trans hG.iPtr
  iLen := h89.trans hG.iLen

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M' : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState}

/-- **`free` of the block `X`** keeps the held bytes of the others. -/
theorem held_free (he : Entry c) {σ' σ'' : RtState} {X : Region} {d1 d2 : MachineData}
    (hrt : c.fr.RtNow σ' (X :: bl) d1) (hnd : X ∉ bl) (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1)
    (hpost : RtPostRel c.rt c.S σ' σ'' (InRange X.1 X.2) (InRange X.1 X.2) d1 d2) {a : BitVec 64} (ha : Held c bl a) :
    d2.dmem.get? a = d1.dmem.get? a := by
  have hXm : X ∈ X :: bl := List.mem_cons_self
  refine hpost.2.2.2.1 _ ?_
  rcases ha with ⟨Y, hY, hin⟩ | ⟨b, n, hb, hin⟩
  · have hYm : Y ∈ X :: bl := List.mem_cons_of_mem _ hY
    have hne : Y ≠ X := fun h ↦ hnd (h ▸ hY)
    have hp : σ'.live.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) := hrt.at'.2.1.2.1
    have hap : Apart X.1 X.2 Y.1 Y.2 :=
      (List.pairwise_cons.mp (hp.perm (List.perm_cons_erase ((hrt.live X).mpr (.inl hXm)))
        fun h ↦ Or.symm h)).1 Y ((List.mem_erase_of_ne hne).mpr ((hrt.live Y).mpr (.inl hYm)))
    have hnw := (hrt.handed X hXm).2.1
    obtain ⟨hmap, hnwY, hH⟩ := hrt.handed Y hYm
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    rintro (h | h | h | h)
    · exact (hH i hi).2.1 h
    · exact he.ok.not_scratchRet_of_heapish (hrt.heapish hYm i hi)
        (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
    · exact not_both_of_apart hap hnw hnwY h hin
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    have hcl := he.ok.clean_of_area hb
    rintro (h | h | h | h)
    · exact Fr.not_own_clean hrt.own hcl hi h
    · exact hcl.2.2 i hi (he.ok.scratch_out hd h)
    · obtain ⟨j, hj, e⟩ := SegRun.inRange_addr h
      exact Fr.heapish_not_clean (hrt.heapish hXm j hj) hcl hi e.symm
    · have := hcl.mapped hk i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)

/-- **A `free` of the block `X`** (at ghost `q`), from a leaf of `A` that writes only the frame to its return `B`,
neither with a window. -/
theorem free_ret (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) {A B : Cut2} (hrsA : A.rs = rs2)
    (hrsB : B.rs = rs2) (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) (haB : B.aliases = []) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 53 ≤ q.1) (h156 : σ.lookup 156 = none) {S : SState} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 12 S lim [] [] = true) (hW : writesWithin S lim0 = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → InLim (A.envAt k g st.data) lim0 a) {e : Sym}
    (hr : S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some e) {X : Region} (hq : e.eval (A.envAt k g st.data) = X.1)
    (hnd : X ∉ bl)
    (hM : HeldM c (X :: bl) M) (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) (hP : PAft c g0 (X :: bl) M g st.data)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = gOf σ (A.envAt k g st.data) j) ∧
      AtD k c D B (PAft c g0 bl M') g' st') st1 := by
  have hrs : A.rs = baseRs ++ [(52, 32), (156, 16)] := hrsA
  have hrs' : B.rs = baseRs ++ [(52, 32), (156, 16)] := hrsB
  obtain ⟨σ', hrt⟩ := hP.rt
  have hXm : X ∈ X :: bl := List.mem_cons_self
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hb0 : (A.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 hrs hA)
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr.1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrt1 : c.fr.RtNow σ' (X :: bl) st1.data := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hdf1 : st1.data.df = false := hm.df.trans hP.df
  have hdi : reg st1.data .rdi = X.1 := (hm.regs .rdi _ hr.2).trans hq
  have hXl : X ∈ σ'.live := (hrt1.live X).mpr (.inl hXm)
  obtain ⟨x1, x2, x3, -, x5, -⟩ := hrt1.at'.2.1.2.2 X hXl
  have hmem1 : M st1.data.dmem := hM _ _ (fun _ hh ↦ held_leaf he hrs hA hm hW hrt hh) hP.mem
  refine (At2.call (B := B) (P' := PAft c g0 bl M') (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc
    (hfree σ' X.2) ⟨⟨hpre, .inr (by rw [hdi]; exact ⟨hXl, x1, x2, fun i hi h ↦ he.ok.not_scratchRet_of_heapish
      (hrt1.heapish hXm i hi) (he.ok.scratch_sub hrsp1 h)⟩)⟩, (by call_rule hdf1)⟩ rfl (σ := σ) (res := []) (resM := [])
    (p := 12) (lim := lim) (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data (InRange X.1 X.2))
    hok fun st2 hq2 ↦ ?_).mono fun _ h ↦ ⟨_, fun j ↦ gC_gok σ [] [] (A.envAt k g st.data) _ j rfl, h⟩
  obtain ⟨⟨σ'', hcase, hh⟩, hdf2⟩ := hq2
  rw [hdi] at hcase
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd h0 x3
  have hgo : ∀ j, gC σ [] [] (A.envAt k g st.data) st2.data j = gOf σ (A.envAt k g st.data) j := fun j ↦
    gC_gok σ [] [] (A.envAt k g st.data) st2.data j rfl
  have hgk : ∀ j < 53, gC σ [] [] (A.envAt k g st.data) st2.data j = g j := fun j hj ↦
    (hgo j).trans (gOf_below (n := 53) hσ hj)
  have hg156 : gC σ [] [] (A.envAt k g st.data) st2.data 156 = g 156 := by
    rw [hgo]
    unfold gOf sv
    rw [h156]
    rfl
  have hheap : ∀ a, InRange X.1 X.2 a → c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr ha
    exact hrt1.heapish hXm i hi
  have hce := Fr.callEff_free he.ok hrt1 hrsp1 hkm (G := InRange X.1 X.2) hheap (fun _ h ↦ h) hpost
    (E := A.envAt k g st.data) (B := B)
    (g' := gC σ [] [] (A.envAt k g st.data) st2.data) (p := 12) (clim := [])
    (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi ↦ by
      have hcl := rs2_clean he hl hrsA hlb hA hr
      exact ⟨Fr.not_own_clean hrt1.own hcl hi, fun h ↦ hcl.2.2 i hi (he.ok.scratch_out hrsp1 h),
        fun h ↦ Fr.heapish_not_clean (hheap _ h) hcl hi rfl⟩)
  refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := B) (p := 12) (by rw [hrsB]; decide),
    fun q hq ↦ (by rw [haB] at hq; cases hq), fun q hq ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · exact frameAl_carry (A := A) (B := B) (g := g) (d := st.data) (mA := []) (mB := [])
      (hrsA.trans (List.append_nil _).symm) (hrsB.trans (List.append_nil _).symm) (hgk 17 (by decide)) hg156
      (fun q hq ↦ hA.m.bounds q.1 q.2 (show q ∈ A.bounds by rw [hbA]; exact hq)) q (by rw [hbB] at hq; exact hq)
  · rw [List.append_nil] at ha
    have ha' : InLim (A.envAt k g st.data) (A.dirty ++ lim0) a ∨ heap c g a ∨ D a :=
      ha.imp_left fun h ↦ inLim_append.mpr ((inLim_append.mp h).imp_right (hlim a))
    exact (frame_covD (A := A) (B := B) hrs hrs' hdA hdB (hgk 17 (by decide)) a ha').elim .inl
      fun h ↦ .inr (.inl h)
  · exact
      { df := hdf2
        ghosts := fun j hj ↦ (hgk j hj).trans (hP.ghosts j hj)
        rt := ⟨σ'', SegRun.Fr.RtNow.take he.ok (bo := [X]) (bl := bl) hrt1 hkm hpost
          (fun a ha ↦ ⟨X, List.mem_singleton_self _, ha⟩)
          (liveSwap_erase x5 hrt1.at'.2.1.2.1 hlive)
          (fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact x5)
          (fun b hb hb' ↦ hnd (List.mem_singleton.mp hb' ▸ hb)) hh⟩
        mem := hM' _ _ (fun _ ha ↦ held_free he hrt1 hnd hrsp1 hkm hpost ha) (hMM _ hmem1) }

/-- **861's step**, a part without names: its names' buffer freed if it has one, to the ids (800). -/
theorem c861_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S)
    {g1 : Nat → BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool} (h71 : g1 71 = h.names.cap)
    (hnd : ∀ b ∈ h.names.block 24, b ∉ bl) (hM : HeldM c (h.names.block 24 ++ bl) M) (hM' : HeldM c bl M')
    (hMM : ∀ d, M d → M' d) (hA : AtD k c D c861 (PIds0 c g0 g1 (h.names.block 24 ++ bl) M h part) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtD k c D c800 (PIds c g0 g1 bl M' h part) g' st') st := by
  have hP : PIds0 c g0 g1 (h.names.block 24 ++ bl) M h part g st.data := hA.p
  have hrs : c861.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨hk1, hk0⟩ := ok_c861
  have hg71 : g 71 = h.names.cap := (hP.hdr.keep 71 (by decide) (by decide)).trans h71
  have hlow : ∀ j < 72, gOf [(74, .lit 0), (72, .lit 4)] (c861.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 72) (by simp) hj
  have hb0 : ∀ p, hsBlk part.1.length p = [] := fun p ↦ by simp [hsBlk, hP.none]
  -- the facts at 800, from the blocks and the memory there
  have fin : ∀ (g' : Nat → BitVec 64) (d : MachineData),
      (∀ j, g' j = gOf [(74, .lit 0), (72, .lit 4)] (c861.envAt k g st.data) j) → PAft c g0 bl M' g' d →
        PIds c g0 g1 bl M' h part g' d := fun g' d hg hQ ↦
    { toPAft := by rw [hb0]; exact hQ
      hdr := hP.hdr.of_keep (fun j hj ↦ (hg j).trans (hlow j hj)) (hg 85) (hg 86) (hg 87) (hg 88) (hg 89)
      buf := fun _ ↦ hg 72
      len := by rw [hP.none]; exact hg 74 }
  refine At2.walk hp hA wk861 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `free`
    have h1 : (!decide (g 71 = 0#64)) = true := (congrArg (fun b ↦ !b) zE.symm).trans hc.1
    have hne : h.names.cap ≠ 0 := fun h0 ↦ by
      rw [hg71, h0] at h1
      exact absurd h1 (by decide)
    have hbk : h.names.block 24 = [(h.names.ptr, 24 * h.names.cap.toNat)] := by
      unfold VecHdr.block
      rw [ite_eq_right hne]
    have hP1 : PAft c g0 (h.names.block 24 ++ bl) M g st.data := hP.toPAft
    rw [hbk] at hP1 hM
    refine (free_ret he hl hfree (A := c861) (B := c800) rfl rfl rfl rfl rfl rfl rfl rfl (by simp) (by decide)
      hk0 (callOk2_within hk0) (fun _ h ↦ h) call_c861_0 (X := (h.names.ptr, 24 * h.names.cap.toNat)) hP.hdr.nPtr
      (hnd _ (by rw [hbk]; exact List.mem_singleton_self _)) hM hM' hMM hA hP1 hm hpc).mono ?_
    rintro st' ⟨g', hg, hB⟩
    exact ⟨g', { hB with p := fin g' st'.data hg hB.p }⟩
  · -- no buffer
    have h1 : (!decide (g 71 = 0#64)) = false := (congrArg (fun b ↦ !b) zE.symm).trans hc.1
    have h0 : h.names.cap = 0 := by
      rw [← hg71]
      simpa using h1
    have hbk : h.names.block 24 = [] := by
      unfold VecHdr.block
      rw [ite_eq_left h0]
    have hP1 : PAft c g0 (h.names.block 24 ++ bl) M g st.data := hP.toPAft
    rw [hbk] at hP1 hM
    have hpc' : st'.pc = Host.addrOf (k + c800.i) := hpc
    have hL : PAft c g0 bl M (gOf [(74, .lit 0), (72, .lit 4)] (c861.envAt k g st.data)) st'.data :=
      hP1.leaf he hrs hA hM hm (edgeOk2_within hk1) fun j hj ↦ hlow j (by omega)
    exact .done _ ⟨_, At2.next hA hm hpc' hk1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAl_carry (A := c861) (B := c800) (g := g) (d := st.data)
        (mA := []) (mB := []) rfl rfl (by rfl) (by rfl)
        fun q hq ↦ hA.m.bounds q.1 q.2 hq)
      (frame_covD (A := c861) (B := c800) (mA := [(52, 32), (156, 16)]) (mB := [(52, 32), (156, 16)])
        rfl rfl rfl rfl (by rfl))
      (fin _ _ (fun _ ↦ rfl) { hL with mem := hMM _ hL.mem })⟩

#guard_axioms c861_step

end

end ProverX64V3Clmul.Execute.ExecOnce
