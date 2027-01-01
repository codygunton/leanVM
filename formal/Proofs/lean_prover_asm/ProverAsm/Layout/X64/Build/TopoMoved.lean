module

public import ProverAsm.Layout.X64.Build.TopoJoin
public import ProverAsm.Layout.X64.Build.CutMoved
public import ProverAsm.Layout.X64.Build.ColdKept
public import ProverAsm.Contract.Prove.WarmStartCore
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The start moved past `TOPOLOGY`'s setup

With `TOPOLOGY` not set at the start `m0`, the build's dispatch calls its setup (1298) and comes back at 218. The
theorems of the cold route start from `TOPOLOGY` set. Here that start is made: `m1` is `m0` but for the bytes that the
setup writes (`TopoW`: `TOPOLOGY`'s 24 and `topoStatics`), which have the values at 218 (`TopoMoved`). The runtime at
`m1` is the start's `σ0`: the setup writes none of its memory, so its invariant holds there.

- `kept_sepT`: a region of the cuts has no byte of `TopoW` but `TOPOLOGY`'s 20 bytes that a dispatch reads;
- `kept_sameT`: the setup and its call keep the other bytes of the cuts' regions;
- `Along.topo`: the runtime along the fragment from `m1` at 218;
- `pb_same`: the start's ghosts at `m1`;
- `topo_moved`: the cut `cD218` at 218 from `m1`, with `TOPOLOGY`'s counts (ghosts 84, 85).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.DispSite (keptRegs)
open ProverX64V3Clmul.DispKit (AtSetupCall)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The start with `TOPOLOGY`'s setup's bytes moved in**: `e`'s values on `TopoW`, `m0`'s elsewhere. -/
structure TopoMoved [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) (e d : DataMem) : Prop where
  new : ∀ q, TopoW tb q → d.get? q = e.get? q
  old : ∀ q, ¬ TopoW tb q → d.get? q = m0.dmem.get? q

end

/-- The cut at `TOPOLOGY`'s slow path without its `Once` word, as it moves to 218. -/
def cTopoM : Cut2 := { T.toT cTopoV with words := cDb.words ++ wStaticsU.tail }

/-- `cD218` without `TOPOLOGY`'s words. -/
def cD218M : Cut2 := { T.toT cD218 with words := cDb.words ++ wStaticsU.tail }

/-- What the setup changes in the regions of `cTopoM`: the slot below the frame, `TOPOLOGY`'s 20 bytes. -/
def topoD : List (Nat × Nat × Nat) := [(0, 0, 8), (9, 0, 20)]

private theorem topo_move : moveOk cTopoM topoD = true := by decide +kernel

private theorem topo_region : ∀ r < 20, (rsD[r]?.map (·.2)) = some 20 → r = 9 := by decide +kernel

private theorem savedD_flat : ∀ p ∈ cD218M.regs, (p.1 = .rsp ∨ p.1 ∈ keptRegs) ∧ flat p.2 = true ∧
    cTopoM.S.reg p.1 = some p.2 := by
  intro p hp
  simp only [cD218M, cD218, cD, T.toT, savedD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [keptRegs], rfl, rfl⟩

private theorem keptRegs_saved : ∀ r ∈ keptRegs, calleeSaved r = true := by decide

public section

theorem exists_topoMoved [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) (e : DataMem) :
    ∃ d, TopoMoved tb m0 e d := by
  classical
  obtain ⟨d, h⟩ := ProverAsm.Runtime.exists_mem fun q ↦ if TopoW tb q then e.get? q else m0.dmem.get? q
  exact ⟨d, fun q hq ↦ (h q).trans (ite_eq_left hq), fun q hq ↦ (h q).trans (ite_eq_right hq)⟩

variable [Host] {k : Nat} {rt rt₀ : Runtime} {S Si n : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {off : Nat} {line : BitVec 64 × Nat} {sc : Scratches} {a : BuildArgs}
  {m0 c m' : MachineData} {d1 : DataMem} {q : BitVec 64}

/-- **A region of the cuts other than `TOPOLOGY`'s 20 bytes has no byte that its setup writes.** -/
theorem kept_sepT (hl : ImageLink proveImageAll tb) (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    {x : BitVec 64 × Nat} (hx : x ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0)
    (hne : x ≠ (addrOf topologyLabel, topoBytes)) (hq : InRange x.1 x.2 q) : ¬ TopoW tb q := by
  rintro ⟨o, ho, hoq⟩
  have hall := setupObj_in setup_sub_proveAll (topoW_sub ho)
  have hne' := topoW_ne o ho
  have read : ∀ r ∈ buildReads proveBuildLoc m0, InRange r.1 r.2 q → False := fun r hr h ↦
    hreads q ⟨_, Obj.region hall, hoq⟩ ⟨r, hr, h⟩
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 q → False := fun l hl' h ↦ by
    obtain ⟨i, hi', rfl⟩ := inRange_eq h
    exact hl.got (Obj.region hall) l hl' i hi' hoq
  have ro : InRegions (ProverAsm.Statement.vtableRegions buildVtables ++ buildRod) q → False := fun h ↦ by
    obtain ⟨r, hr, h⟩ := mem_back h
    refine obj_fixed hl hall (r := r) ?_ h hoq
    rcases List.mem_append.mp hr with hr | hr
    · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_left _ hr))).1
    · rcases List.mem_append.mp hr with hr | hr
      · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_left _ hr))).1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
        · exact (buildRo_fixed (List.mem_append_right _ (List.mem_append_right _ hr))).1
  rcases List.mem_append.1 hx with hr | hr
  swap
  · exact ro (lcpi_back hr hq)
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl', rfl⟩) | ⟨y, hy, rfl⟩) | rfl)
  · exact (image_off_frame hi hS8 hS ⟨_, Obj.region (setupObj_in setup_sub_prove (topoW_sub ho)), hoq⟩).2
      hq
  · exact read _ (by simp [buildReads]) hq
  · exact read _ (by simp [buildReads]) hq
  · exact got "malloc" (by simp [runtimeSyms]) hq
  · exact obj_disjoint hl hall (setupObj_in setup_sub_proveAll inTask_obj) hne'.1 hoq hq
  · exact got l ((by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl') hq
  · rcases List.mem_cons.1 (show y ∈ (topologyLabel, 80, 20) :: (poolLabel, 81, 12) :: (globalPanicCountLabel, 82, 8) ::
        labR.drop 3 from hy) with rfl | hy
    · exact hne rfl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact obj_disjoint hl hall (setupObj_in setup_sub_proveAll (o := .static (poolLabel, 16)) (by decide +kernel))
        hne'.2.1 hoq (Nat.lt_of_lt_of_le hq (show 12 ≤ 16 by decide))
    rcases List.mem_cons.1 hy with rfl | hy
    · exact obj_disjoint hl hall (setupObj_in setup_sub_proveAll (o := .static (globalPanicCountLabel, 8))
        (by decide +kernel)) hne'.2.2 hoq hq
    · exact ro (lab_fixed hy hq)
  · exact read _ (by simp [buildReads]) hq

/-- **A byte of the cuts' regions that `TOPOLOGY`'s setup writes is one of its 20 bytes that a dispatch reads.** -/
theorem kept_topoW (hl : ImageLink proveImageAll tb) (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hw : TopoW tb q) :
    InRange (addrOf topologyLabel) topoBytes q := by
  obtain ⟨x, hx, hin⟩ := hq
  by_cases he : x = (addrOf topologyLabel, topoBytes)
  · subst he; exact hin
  · exact absurd hw (kept_sepT hl hi hS8 hS hreads hx he hin)

/-- **The setup and its call keep the bytes of the cuts' regions** but `TOPOLOGY`'s 20 and the 8 below the frame: `st` the
state at the slow path, `c` the setup's entry, `m'` its return. -/
theorem kept_sameT (h : BuildPreCore cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hl : ImageLink proveImageAll tb) (hi : ImageOffFrame S tb m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) {it : BitVec 64} {st : MachineData}
    (hr : Along rt S σ0 it m0 σ st) {back : Nat}
    (hC : AtSetupCall k back (rspOf m0 - 16#64) keptRegs st c) (hSi : Si + 8 ≤ S) (h16 : 16 ≤ S)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Si σ σ' G c m') (hG : ∀ q, G q → TopoW tb q)
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
    (hp : ¬ InRange (addrOf topologyLabel) topoBytes q) (h8 : ¬ InRange (rspOf m0 - 8#64) 8 q) :
    m'.dmem.get? q = st.dmem.get? q := by
  obtain ⟨ho, hm, hst⟩ := keep_offCore h hS8 hq
  have h1 := h.rtPre.1.1
  have hF := (rspOf m0).isLt
  have hql := q.isLt
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have e16 : (rspOf m0 - 16#64).toNat = (rspOf m0).toNat - 16 := Fragment.sub_toNat (x := rspOf m0) (n := 16) (by omega)
  have eS : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := Fragment.sub_toNat h1
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e8]; omega), e8] at h8
  rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS] at hst
  have hc : rspOf c = rspOf m0 - 8#64 := by rw [hC.rsp]; bv_omega
  have hmc : (c.dmem.get? q).isSome := hC.kept q (hr.kept q ho hm)
  refine (hpost.2.2.2.1 q fun hx ↦ ?_).trans (hC.same q fun hx ↦ ?_)
  · rcases hx with hx | hx | hx | hx
    · exact (hr.own q hx).elim ho fun hu ↦ unm_none hu hm
    · unfold scratch at hx
      have eI : (rspOf m0 - 8#64 - BitVec.ofNat 64 Si).toNat = (rspOf m0).toNat - 8 - Si := by
        rw [Fragment.sub_toNat (x := rspOf m0 - 8#64) (n := Si) (by rw [e8]; omega), e8]
      rw [hc, NativeRustcX64.Sym.inRange_iff (by rw [eI]; omega), eI] at hx
      omega
    · exact hp (kept_topoW hl hi hS8 h1 hreads hq (hG q hx))
    · rw [Option.isNone_iff_eq_none.mp hx] at hmc; cases hmc
  · rw [NativeRustcX64.Sym.inRange_iff (by rw [e16]; omega), e16] at hx
    omega

/-- **The runtime along the fragment from the moved start at 218**: `σ` at the setup's call `c`, `σ'` at its return
`m'`, `e` the state at 218 with `m'`'s memory. -/
theorem Along.topo {it : BitVec 64} {st e : MachineData} (hr : Along rt S σ0 it m0 σ st) {back : Nat}
    (hC : AtSetupCall k back (rspOf m0 - 16#64) keptRegs st c)
    (hslot : ∀ q, InRange (rspOf m0 - 16#64) 16 q → scratchRet m0 S q ∧ (m0.dmem.get? q).isSome)
    (hSi : Si + 8 ≤ S) (hS : S ≤ (rspOf m0).toNat) (hS8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Si σ σ' G c m') (hng : NoGift σ σ' c) (hkl : KeepsLive σ σ') (hnew : NewFromRt σ σ' c)
    (hhk : HoleKept c m') (hG : ∀ q, G q → TopoW tb q) (hmem : ∀ q, e.dmem.get? q = m'.dmem.get? q)
    (M : TopoMoved tb m0 e.dmem d1) (hw0 : ∀ q, TopoW tb q → (m0.dmem.get? q).isSome)
    (hw1 : ∀ q, TopoW tb q → (e.dmem.get? q).isSome) :
    Along rt S σ0 it { m0 with dmem := d1 } σ' e := by
  have unm1 : ∀ {q}, Unm m0 q → Unm { m0 with dmem := d1 } q := fun {q} hu ↦ by
    by_cases hw : TopoW tb q
    · exact absurd (hw0 q hw) (by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu]; simp)
    · unfold Unm; show (d1.get? q).isNone; rw [M.old q hw]; exact hu
  have noneC : ∀ {q}, (c.dmem.get? q).isNone → σ0.own q ∨ Unm m0 q := fun {q} hn ↦
    hr.none (by
      cases hs : st.dmem.get? q with
      | none => rfl
      | some _ =>
        have := hC.kept q (by rw [hs]; rfl)
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this)
  have hc : rspOf c = rspOf m0 - 8#64 := by rw [hC.rsp]; bv_omega
  have hF := (rspOf m0).isLt
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have eS : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := Fragment.sub_toNat hS
  have scr : ∀ {q}, scratch c Si q → scratchRet m0 S q := fun {q} hx ↦ by
    unfold scratch at hx
    unfold scratchRet
    have eI : (rspOf m0 - 8#64 - BitVec.ofNat 64 Si).toNat = (rspOf m0).toNat - 8 - Si := by
      rw [Fragment.sub_toNat (x := rspOf m0 - 8#64) (n := Si) (by rw [e8]; omega), e8]
    rw [hc, NativeRustcX64.Sym.inRange_iff (by rw [eI]; omega), eI] at hx
    rw [NativeRustcX64.Sym.inRange_iff (by rw [eS]; omega), eS]
    omega
  have hth := hpost.2.2.2.2.2.2
  refine ⟨ProverX64V3Clmul.Runtime.RtAt.of_same (W := fun _ ↦ False) ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩
      (fun q h ↦ by rw [hmem]; exact h) (fun q _ ↦ hmem q) (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h,
    fun q ho ↦ ((hng q ho).elim (hr.own q) noneC).imp_right unm1, fun b hb ↦ hkl b (hr.live b hb),
    fun b hb hb0 q hq ↦ ?_, ⟨hth.1.trans hr.threads.1, hth.2.trans hr.threads.2⟩, fun q hq hn ↦ ?_,
    fun q hn hm ↦ ?_, fun q hm hn hsc hf hit ↦ ?_⟩
  · by_cases h1 : b ∈ σ.live
    · exact (hr.new b h1 hb0 q hq).imp_right unm1
    · exact ((hnew b hb h1 q hq).elim (hr.own q) noneC).imp_right unm1
  · have hw : ¬ TopoW tb q := fun hw ↦ by
      have h1 := hw1 q hw
      rw [← M.new q hw, Option.isNone_iff_eq_none.mp hn] at h1
      cases h1
    have h0 : (m0.dmem.get? q).isNone := by rw [← M.old q hw]; exact hn
    have hsl : ¬ InRange (rspOf m0 - 16#64) 16 q := fun hx ↦ by
      have h1 := (hslot q hx).2
      rw [Option.isNone_iff_eq_none.mp h0] at h1
      cases h1
    rw [hmem]
    exact hhk q hq (by rw [hC.same q hsl]; exact hr.hole q hq h0)
  · by_cases hw : TopoW tb q
    · exact hw1 q hw
    have hm0 : (m0.dmem.get? q).isSome := by rw [← M.old q hw]; exact hm
    rw [hmem]
    exact hpost.1.2 q (fun hx ↦ hx.elim (fun ho ↦ (hr.own q ho).elim hn fun hu ↦ unm_none hu hm0) id)
      (hC.kept q (hr.kept q hn hm0))
  · by_cases hw : TopoW tb q
    · exact (M.new q hw).symm
    show e.dmem.get? q = d1.get? q
    have hm0 : (m0.dmem.get? q).isSome := by rw [← M.old q hw]; exact hm
    have hst := hr.fixed q hm0 hn hsc hf hit
    have hsl : ¬ InRange (rspOf m0 - 16#64) 16 q := fun hx ↦ hsc (hslot q hx).1
    have hcm : (c.dmem.get? q).isSome := hC.kept q (by rw [hst]; exact hm0)
    rw [M.old q hw, hmem, hpost.2.2.2.1 q fun hx ↦ ?_, hC.same q hsl, hst]
    rcases hx with hx | hx | hx | hx
    · exact (hr.own q hx).elim hn fun hu ↦ unm_none hu hm0
    · exact hsc (scr hx)
    · exact hw (hG q hx)
    · rw [Option.isNone_iff_eq_none.mp hx] at hcm; cases hcm

/-- **A block handed out along the fragment before the setup** is one from the moved start after it. -/
theorem freshK_topo {it : BitVec 64} {st e : MachineData} (hr : Along rt S σ0 it m0 σ st) {back : Nat}
    (hC : AtSetupCall k back (rspOf m0 - 16#64) keptRegs st c) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Si σ σ' G c m') (hkl : KeepsLive σ σ') (hmem : ∀ q, e.dmem.get? q = m'.dmem.get? q)
    (M : TopoMoved tb m0 e.dmem d1) (hw0 : ∀ q, TopoW tb q → (m0.dmem.get? q).isSome)
    {b : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 b st) : FreshK σ0 σ' { m0 with dmem := d1 } b e := by
  refine ⟨hkl _ hf.1, hf.2.1, fun i hi ↦ ?_, hf.2.2.2.1, fun i hi ↦ (hf.2.2.2.2 i hi).imp_right fun hu ↦ ?_⟩
  · rw [hmem]
    exact hpost.1.2 _ (fun hx ↦ hx.elim (hr.rt.2.1.1 b hf.1 i hi) id) (hC.kept _ (hf.2.2.1 i hi))
  · by_cases hw : TopoW tb (b.1 + BitVec.ofNat 64 i)
    · exact absurd (hw0 _ hw) (by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu]; simp)
    · unfold Unm; show (d1.get? _).isNone; rw [M.old _ hw]; exact hu
/-- **`cTopoV` with `TOPOLOGY`'s counts pinned** (`pinTopo`): `cTopoV` mentions neither. -/
theorem pinTopoU {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σ0 T sc a it m0 cTopoV (PTopoU rt S σ0 k tb it m0) g st) (perf eff : BitVec 64) :
    AtB k σ0 T sc a it m0 cTopoV (PTopoU rt S σ0 k tb it m0) (setG (setG g 84 perf) 85 eff) st := by
  have hrs : ∀ j, 84 ≤ j → j ≤ 85 → ∀ p ∈ cTopoV.rs, p.1 ≠ j := by decide
  have hc : ∀ {g'' : Nat → BitVec 64}, (∀ j < 84, g'' j = g j) → g'' 87 = g 87 →
      PTopoU rt S σ0 k tb it m0 g'' st.data := fun he h87 ↦
    ⟨hA.p.1.congr fun j hj ↦ he j (by omega), h87.trans hA.p.2⟩
  refine (hA.update (j := 84) (x := perf) (by decide) (hrs 84 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl)
    (hc (fun j hj ↦ setG_ne (by omega)) (setG_ne (by omega)))).update (j := 85) (x := eff) (by decide)
    (hrs 85 (by decide) (by decide)) (by decide) (fun _ => Iff.rfl) (hc (fun j hj ↦ ?_) ?_)
  · rw [setG_ne (by omega), setG_ne (by omega)]
  · rw [setG_ne (by omega), setG_ne (by omega)]

omit [Host] in
private theorem words_sub : ∀ w ∈ cD.words, w ∈ (cDb.words ++ wStaticsU.tail) ++
    [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩] := by decide +kernel

/-- **`g_powers`' dispatch at 218 from the moved start**: from the slow path of `TOPOLOGY`'s test (1298, `cTopoV`), the
setup's call `c` and return `m'` (`topo_call`), the state `e` at 218 is at `cD218` from the start `m1` whose memory `d1`
has the setup's bytes (`TopoMoved`), the runtime the start's `σ0`, `TOPOLOGY`'s counts the setup's (ghosts 84, 85). -/
theorem topo_moved (h : BuildPreCore (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSi : Si + 8 ≤ S) (h16 : 16 ≤ S) (hl : ImageLink proveImageAll tb) (hiF : ImageOffFrame S tb m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hw0 : ∀ q, TopoW tb q → (m0.dmem.get? q).isSome) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 cTopoV
      (PTopoU rt S σ0 k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ st.data)
    (hbuf : (g 26 = 0 ∧ g 22 = 8) ∨ FreshK σ0 σ m0 (g 22, 8 * (g 26).toNat) st.data)
    (hC : AtSetupCall k 1301 (rspOf m0 - 16#64) keptRegs st.data c) (hcc : ColdAt proveImage rt σ tb off line c)
    (hB : TopoBack rt Si σ c m') {e : MachineData} (hrsp : rspOf e = rspOf m0)
    (hmem : ∀ q, e.dmem.get? q = m'.dmem.get? q) (hregs : ∀ r ∈ keptRegs, reg e r = reg m' r) (hdf : e.df = m'.df)
    (M : TopoMoved tb m0 e.dmem d1) :
    ∃ nT, TopologyAt nT d1 ∧ nT < 2 ^ 64 ∧ (∀ q, TopoW tb q → (d1.get? q).isSome) ∧ StdUsable tb m'.dmem ∧
      RandomStatics m'.dmem ∧ ∃ g',
      AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } cD218
        (PD rt S σ0 nT k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 }) g' ⟨e, Host.addrOf (k + 218)⟩ := by
  obtain ⟨σ', nT, hpost, hng, hkl, htop, hT, hhk, hnew, hstd, hrnd, hdf'⟩ := hB
  have htb : σ.tls 0 = tb := hcc.main
  have hG : ∀ q, (InRange (addrOf topologyLabel) 24 q ∨ InStatics (topoStatics (σ.tls 0)) q) → TopoW tb q :=
    fun q hq ↦ topoW_of (by rw [htb] at hq; exact hq)
  obtain ⟨perf, eff, ht0, ht8, ht16, hTe, -⟩ := ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop
    (d' := e.dmem) fun i _ ↦ hmem _
  have hperf : (BitVec.ofNat 64 perf).toNat = perf := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht0.2 ▸ wordOf_lt _ _ 8)]
  have heff : (BitVec.ofNat 64 eff).toNat = eff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ht8.2 ▸ wordOf_lt _ _ 8)]
  have hstk := h.rtPre.1
  have h1 : S ≤ (rspOf m0).toNat := hstk.1
  have hF := (rspOf m0).isLt
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  -- the setup's bytes are data memory after it
  have hw1 : ∀ q, TopoW tb q → (e.dmem.get? q).isSome := fun q ⟨o, ho, hq⟩ ↦ by
    have hr' : o.at tb ∈ imageRegions proveImage tb := Obj.region (setupObj_in setup_sub_prove (topoW_sub ho))
    rw [hmem]
    exact hpost.1.2 q (fun hx ↦ hx.elim ((hcc.image _ hr').2 q hq).1 id) (BarFix.mapped (hcc.image _ hr').1 hq)
  -- the moved start's frame and arguments are the start's
  have frameOld : ∀ q, Fragment.InFrag m0 2888 q → d1.get? q = m0.dmem.get? q := fun q hq ↦
    M.old q fun ⟨o, ho, hw⟩ ↦
      (image_off_frame hiF hS8 h1 ⟨_, Obj.region (setupObj_in setup_sub_prove (topoW_sub ho)), hw⟩).2 hq
  have readsOld : ∀ r ∈ buildReads proveBuildLoc m0, ∀ q, InRange r.1 r.2 q → d1.get? q = m0.dmem.get? q :=
    fun r hr' q hq ↦ M.old q fun ⟨o, ho, hw⟩ ↦
      hreads q ⟨_, Obj.region (setupObj_in setup_sub_proveAll (topoW_sub ho)), hw⟩ ⟨r, hr', hq⟩
  have eG : startG (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } = startG (tb + addrOf inTaskDtpoffLabel) m0 :=
    startG_same fun _ ho ↦ frameOld _ (rsp_frag (inR _ ho))
  have eK : keptRegions (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } =
      keptRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
    unfold keptRegions
    rw [← c0_regions, eG, c0_regions]
  have hw : word d1 (rspOf m0) = word m0.dmem (rspOf m0) := congrFun eG 16
  -- `TOPOLOGY`'s counts pinned
  have hA' := pinTopoU hA (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)
  set g' := setG (setG g 84 (BitVec.ofNat 64 perf)) 85 (BitVec.ofNat 64 eff) with hg'
  have hgl : ∀ j < 84, g' j = g j := fun j hj ↦ by
    simp only [hg', setG_ne (show j ≠ 85 by omega), setG_ne (show j ≠ 84 by omega)]
  have h84 : g' 84 = BitVec.ofNat 64 perf := by simp [hg', setG]
  have h85 : g' 85 = BitVec.ofNat 64 eff := by simp [hg', setG]
  obtain ⟨⟨⟨hPB, -⟩, h23⟩, h87⟩ := id hA'.p
  have hrs : cTopoV.rs[0]? = some (17, 2888 + 8) := rfl
  have hrspst : rspOf st.data = rspOf m0 := by
    refine (hA'.m.regs .rsp (.ptr 0 8) rfl).trans ((eval_ptr (Fragment.region0 hA' hrs st.data) 8).trans ?_)
    rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
    exact BitVec.add_zero _
  have hg3 : g' 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g' 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g' 56 = tb + addrOf inTaskDtpoffLabel := ⟨hPB.2.1, hPB.2.2.1, hPB.2.2.2.1⟩
  have elem : ∀ {r b n'}, (cTopoV.regions g')[r]? = some (b, n') → (b, n') ∈ keptRegions (tb + addrOf inTaskDtpoffLabel)
      m0 := fun hb ↦ regionsD_elem hA' rfl rfl hg3 h87 hb
  have h0 : (cTopoV.regions g')[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA' rfl st.data
  have hfb := Fragment.fragBase_toNat (m := m0) h.frame.1
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have low : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q ↔ (rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
      fun {q} ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e8]; omega), e8]
    omega
  -- the slot of the setup's call, on the stack
  have hslot : ∀ q, InRange (rspOf m0 - 16#64) 16 q → scratchRet m0 S q ∧ (m0.dmem.get? q).isSome := fun q hx ↦
    have hs : scratchRet m0 S q := Disp.site_frame (N := 8) h1 (by omega) (by omega) (inRange_le hx (by decide))
    ⟨hs, BarFix.mapped hstk.2.2 hs⟩
  have hrT : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } σ' e :=
    Along.topo hr hC hslot hSi h1 hstk.2.1 hpost hng hkl hnew hhk hG hmem M hw0 hw1
  have hP : PD rt S σ0 nT k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } g' e := by
    refine ⟨⟨⟨pb_same frameOld readsOld ⟨hdf.trans hdf', hPB.2⟩, σ', hrT, ?_⟩, h23⟩, ?_, h87⟩
    · rw [hgl 26 (by decide), hgl 22 (by decide)]
      exact hbuf.imp (fun h ↦ h.1) (freshK_topo hr hC hpost hkl hmem M hw0)
    · rw [h84, h85, hperf, heff, hTe]
  -- the cut moved
  have hTw : T.AtT k m0 cTopoM (PTopoU rt S σ0 k tb (tb + addrOf inTaskDtpoffLabel) m0) g' st :=
    (At2.toT rfl hA').words fun w hw ↦ List.mem_append.mpr ((List.mem_append.mp hw).imp id List.mem_of_mem_tail)
  have hc := cut_moved (m1 := { m0 with dmem := d1 }) (st' := ⟨e, Host.addrOf (k + 218)⟩) (B := cD218M) (C := topoD)
    hTw rfl hw rfl rfl rfl rfl rfl rfl rfl rfl topo_move rfl (fun p hp ↦ ?_) (fun r b n' hb i hi hCr ↦ ?_)
    (fun r b n' hb i hi ↦ ?_) hP
  rotate_left
  · obtain ⟨h1', h2', h3'⟩ := savedD_flat p hp
    refine Eq.trans ?_ ((hTw.m.regs p.1 p.2 h3').trans (eval_flat (E := cD218M.envAt k g' e)
      (E' := cTopoM.envAt k g' st.data) rfl (fun _ ↦ rfl) p.2 h2'))
    rcases h1' with h1' | h1'
    · rw [h1']
      exact hrsp.trans hrspst.symm
    · exact (hregs p.1 h1').trans ((hpost.1.1 p.1 (keptRegs_saved p.1 h1')).trans (hC.regs p.1 h1'))
  · have hb' : (cTopoV.regions g')[r]? = some (b, n') := hb
    have hk := elem hb'
    have hr20 : r < 20 := by
      have := (List.getElem?_eq_some_iff.mp hb').1
      rwa [Cut.regions, List.length_map] at this
    show e.dmem.get? _ = st.data.dmem.get? _
    rw [hmem]
    refine kept_sameT h hS8 hl hiF hreads hr hC hSi h16 hpost hG ⟨_, hk, inR _ hi⟩ ?_ fun hx ↦ ?_
    · by_cases h20 : n' = 20
      · subst h20
        have h9 : r = 9 := topo_region r hr20 (by
          have hb := hb'
          rw [Cut.regions_get] at hb
          obtain ⟨y, hy, hyb⟩ := Option.map_eq_some_iff.mp hb
          rw [show rsD[r]? = some y from hy]
          exact congrArg some (Prod.mk.inj hyb).2)
        exact absurd ⟨Nat.zero_le i, hi⟩ (hCr (9, 0, 20) (by decide) h9.symm)
      · intro hx
        exact kept_sepT hl hiF hS8 h1 hreads hk (fun he ↦ h20 (congrArg Prod.snd he)) (inR _ hi)
          ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide)⟩
    · have hx := low.1 hx
      have hnwb := hA'.wf.noWrap r b n' hb'
      have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [hbi] at hx
      by_cases hr0 : r = 0
      · subst hr0
        rw [h0] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hCr (0, 0, 8) (by decide) rfl ⟨Nat.zero_le i, show i < 8 by omega⟩
      · have := hA'.wf.disjointOf 0 r _ _ _ _ (show 0 ∉ roD by decide) (Ne.symm hr0) h0 hb'
        rw [hfb] at this
        omega
  · have hb' : (cTopoV.regions g')[r]? = some (b, n') := hb
    obtain ⟨ho, hm, -⟩ := keep_offCore h hS8 ⟨_, elem hb', inR _ hi⟩
    show (e.dmem.get? _).isSome
    rw [hmem]
    exact hpost.1.2 _ (fun hx ↦ hx.elim (fun hx ↦ (hr.own _ hx).elim ho fun hu ↦ unm_none hu hm) id)
      (hC.kept _ (hr.kept _ ho hm))
  -- `TOPOLOGY`'s words
  have hb9 : (cD218M.envAt k g' e).base 9 = addrOf topologyLabel := hc.m.labels topologyLabel 9 rfl
  have hc2 := hc.addWords (ws := [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩]) fun w hw i hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [hb9]
    · rw [Nat.zero_add]
      exact byte_of_word ht0 (x := g' 84) (by rw [h84, hperf]) hi
    · rw [← add_ofNat_add]
      exact byte_of_word ht8 (x := g' 85) (by rw [h85, heff]) hi
    · rw [← add_ofNat_add]
      exact byte_of_word ht16 (x := 0#64) rfl hi
  have hc3 := hc2.words (ws := cD.words) words_sub
  have htop1 : TopologyAt nT d1 := ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop fun i hi ↦
    (M.new _ ⟨_, List.mem_cons_self, inR _ (show i < 24 by unfold topoBytes at hi; omega)⟩).trans (hmem _)
  refine ⟨nT, htop1, hT, fun q hw ↦ by rw [M.new q hw]; exact hw1 q hw, htb ▸ hstd, hrnd, g', ?_⟩
  refine {
    pc := rfl
    fixed := hc3.fixed
    wf := hc3.wf
    m := hc3.m
    kept := KeptOff.rel fun q hn hm ↦ hrT.kept q (fun ho ↦ hn (loose_own (.inl ho))) hm
    frame := fun q hq ↦ ?_
    outer := fun r b n' hb _ i hi ho ↦ ?_
    born := fun r hr ↦ absurd hr List.not_mem_nil
    p := hP }
  · have hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
      refine Classical.byContradiction fun hn ↦ hq (.inr (.inr (.inl ?_)))
      unfold OutA
      rw [eK]
      exact hn
    by_cases hw : TopoW tb q
    · exact (M.new q hw).symm
    show e.dmem.get? q = d1.get? q
    have h0' : (cD218.regions g')[0]? = some (Fragment.fragBase m0, 2888 + 8) := h0
    have hnl : ¬ InRange (rspOf m0 - 8#64) 8 q := fun hx ↦ hq (.inl ⟨(0, 0, 480),
        List.mem_append_left _ List.mem_cons_self, _, _, h0', by
      have := low.1 hx
      rw [hfb]; show _ + 0 ≤ _; omega, by
      have := low.1 hx
      rw [hfb]; show _ < _ + 480; omega⟩)
    rw [M.old q hw, hmem]
    refine (kept_sameT h hS8 hl hiF hreads hr hC hSi h16 hpost hG hk
      (fun hx ↦ hw ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide)⟩) hnl).trans
      (hA'.frame q ?_)
    rintro (hx | hx | hx | hx)
    · exact hq (.inl hx)
    · exact hx.elim
    · exact hx hk
    · refine hq (.inr (.inr (.inr ?_)))
      show (d1.get? q).isNone
      rw [M.old q hw]
      exact hx
  · unfold OutA at ho
    rw [eK] at ho
    exact ho ⟨_, elem hb, inR _ hi⟩

#guard_axioms kept_sepT
#guard_axioms kept_sameT
#guard_axioms Along.topo
#guard_axioms freshK_topo
#guard_axioms pinTopoU
#guard_axioms topo_moved
end

end ProverAsm.Layout.X64.Build
