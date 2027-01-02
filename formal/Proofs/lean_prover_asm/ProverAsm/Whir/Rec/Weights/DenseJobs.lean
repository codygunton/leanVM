module

public import ProverAsm.Whir.Rec.Weights.DispKit
public import ProverAsm.Whir.Rec.Weights.GlueMem
public import ProverAsm.Whir.Rec.Weights.Site60
public import ProverAsm.Whir.Rec.Weights.Site61
public import ProverX64V3Clmul.Whir.InducePacked.Run
public import ProverX64V3Clmul.Whir.InduceBasis.Run
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Whir.Chunks.Contract
public meta import ProverX64V3Clmul.Whir.InducePacked.Contract
public meta import ProverX64V3Clmul.Whir.InduceBasis.Contract
public meta import ProverAsm.Contract.Whir.X64

/-!
# The dense expansion of the queries: the data of its two jobs (x86-64)

- `body_of`: a chunk job is one of the body's if it reads the frame, held blocks that are not its output, and read-only data.
- `packed_body`, `basis_body`: so are the job of the packed weights and the job of the outputs. `siteRo_of`: what a site asks of the read-only data.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Open ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob shuffle TabAt es_agree)
open ProverX64V3Clmul.Whir.ChunkWalk (ks_agree)
open ProverX64V3Clmul.Whir.InducePacked (InducePackedAt inducePackedJob inducePackedLabel inducePacked_ok)
open ProverX64V3Clmul.Whir.InduceBasis (InduceBasisAt induceBasisJob induceBasisLabel induceBasis_ok PacksAt packs_agree)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverAsm.Model.Whir.Induce (Weights8)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where the job of the packed weights finds its data**: the buffer `b`, the weights at `wp`, the high tensors at `hp`. -/
def packedAt (m0 : MachineData) (b wp hp : BitVec 64) : InducePackedAt := ⟨⟨fr m0 608, fr m0 376, fr m0 640, fr m0 1168, b⟩, fr m0 3136, wp, fr m0 136, fr m0 600, fr m0 552, hp⟩

/-- The words that the job reads, in the frame: `mu` variables, `q` weights. -/
def packedPtrs (m0 : MachineData) (b wp hp : BitVec 64) (mu q : Nat) : List (Nat × Nat) :=
  [(608, (fr m0 376).toNat), (376, (fr m0 640).toNat), (384, (fr m0 1168).toNat), (1168, b.toNat), (1176, (q + 7) / 8), (1184, (q + 7) / 8 * 2 ^ (mu - mu / 2)), (640, (fr m0 3136).toNat), (3136, wp.toNat), (3144, q), (3152, (fr m0 136).toNat),
    (3160, (fr m0 600).toNat), (3168, (fr m0 552).toNat), (136, q * 2 ^ (mu - mu / 2)), (144, hp.toNat), (152, q * 2 ^ (mu - mu / 2)), (600, mu), (552, mu / 2)]

/-- The regions of the frame that the job reads. -/
def packedFr : List (Nat × Nat) := [(608, 8), (376, 16), (1168, 24), (640, 8), (3136, 40), (136, 24), (600, 8), (552, 8)]

/-- The read-only data that the job reads. -/
def packedRo [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI686_0", 16)]

/-- **Where the job of the outputs finds its data**: the buffer `b`, the low tensors at `lp`, the packs at `qp`. -/
def basisAt (m0 : MachineData) (b lp qp : BitVec 64) : InduceBasisAt := ⟨⟨fr m0 640, fr m0 608, fr m0 744, fr m0 1168, b⟩, fr m0 3136, fr m0 256, fr m0 456, fr m0 960, fr m0 952, lp, qp⟩

/-- The words that the job reads, in the frame: `mu` variables, `G` groups of queries. -/
def basisPtrs (m0 : MachineData) (b lp qp : BitVec 64) (mu G : Nat) : List (Nat × Nat) :=
  [(640, (fr m0 608).toNat), (608, (fr m0 744).toNat), (616, (fr m0 1168).toNat), (1168, b.toNat), (1176, 2 ^ (mu / 2)), (1184, 2 ^ mu), (744, (fr m0 3136).toNat), (3136, (fr m0 256).toNat), (3144, (fr m0 456).toNat),
    (3152, (fr m0 960).toNat), (3160, (fr m0 952).toNat), (256, G * 8 * 2 ^ (mu / 2)), (264, lp.toNat), (272, G * 8 * 2 ^ (mu / 2)), (456, G * 8), (960, G * 2 ^ (mu - mu / 2)), (968, qp.toNat), (976, G * 2 ^ (mu - mu / 2)), (952, G)]

def basisFr : List (Nat × Nat) := [(640, 8), (608, 16), (1168, 24), (744, 8), (3136, 32), (256, 24), (456, 8), (960, 24), (952, 8)]

def basisRo [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI687_0", 16)]

/-- The regions `Fs` of the frame are below its end and apart from what the site writes. -/
def frFree (C : SiteC) (Fs : List (Nat × Nat)) : Bool := Fs.all fun x ↦ Nat.ble (x.1 + x.2 + 49) recFrame && C.frW.all fun y ↦ Nat.ble (y.1 + y.2 + 48) recFrame && (Nat.ble (y.1 + y.2) x.1 || Nat.ble (x.1 + x.2) y.1)

end

public section

theorem tabs_mem2 : (".LCPI686_0", shuffle) ∈ recTables ++ calleeTables ∧ (".LCPI687_0", shuffle) ∈ recTables ++ calleeTables := by heavy_decide

theorem tabs_align2 : tableAlign ".LCPI686_0" = 16 ∧ tableAlign ".LCPI687_0" = 16 := by decide +kernel

theorem vts_mem : (induceWeightsVtableLabel, inducePackedLabel) ∈ whirVtables ∧ (induceBasisVtableLabel, induceBasisLabel) ∈ whirVtables := by heavy_decide

theorem packedRo_sub [Kraken.Labels] : ∀ r ∈ packedRo, r ∈ readOnly := fun r hr ↦ by
  obtain rfl := List.mem_singleton.mp hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, tabs_mem2.1, rfl⟩))

theorem basisRo_sub [Kraken.Labels] : ∀ r ∈ basisRo, r ∈ readOnly := fun r hr ↦ by
  obtain rfl := List.mem_singleton.mp hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, tabs_mem2.2, rfl⟩))

/-- The number of the chunks. -/
theorem chunk_count {w c : Nat} (hw : 0 < w) : (w * c + w - 1) / w = c := by
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm c w]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm c w]; omega

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 s : MachineData} {own ts : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {F' : Nat} {C : SiteC}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The read-only data of a site and `IN_TASK`**, from the entry. -/
theorem siteRo_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) {vt l : Label} (hm : (vt, l) ∈ whirVtables) :
    SiteRo S σ T pool wp tb cell sc taken a.ps m0 vt (Kraken.label! l) := by
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf vt) vtableCall (Kraken.label! l) := hc.2.2.2.2.2.2.1 (vt, l) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf vt, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(vt, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), rfl⟩, rfl⟩)))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

/-- A table's bytes at a later state. -/
theorem tab_keep (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hsub : ∀ r ∈ ts, r ∈ readOnly)
    {t : Label × List UInt8} (ht : t ∈ recTables ++ calleeTables) (hlen : tableAlign t.1 = t.2.length) (hr : ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ ts) : TabAt s.dmem t.1 t.2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ : TableAt m0 S t := hE.pre.2.2.2.2.1.2.2.1 t ht
  refine ⟨fun i hi ↦ ?_, by rw [← hlen]; exact h2⟩
  have R := (ro_of hE hI).sub hsub
  have hq : InRegions ts (addrOf t.1 + BitVec.ofNat 64 i) := ⟨_, hr, inRange_lt' hi⟩
  obtain ⟨a1, -, -, -, -, a6⟩ := R.now H h hq
  refine (L.same _ fun hx ↦ hx.elim (fun hx ↦ a6 (H.stkR.mpr ?_)) fun hx ↦ ?_).trans (a1.trans (h1 i hi))
  · have := H.rsp
    unfold FrLow at hx
    omega
  · exact (R.free _ hq).2.2.2 hx

/-- **A chunk job is one of the body's**, in a state `s` that the code reaches from the cut with writes to its frame and `IN_TASK` only: `bb` is its output's block, `Fs` what it reads of the frame. -/
theorem body_of (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') (hsub : ∀ r ∈ ts, r ∈ readOnly) {J : ChunkJob} {bb : BitVec 64 × Nat} (hbb : bb ∈ own) (hb : bb.1 = J.base) (hbn : J.sz * J.n ≤ bb.2) {Fs : List (Nat × Nat)} (hFs : frFree C Fs = true)
    (hrd : ∀ q, J.Reads q → (∃ x ∈ Fs, InRange (fr m0 x.1) x.2 q) ∨ (∃ b ∈ own, b ≠ bb ∧ InRange b.1 b.2 q) ∨ InRegions ts q) (hdata : J.data = fr m0 C.env) (ok : J.Ok)
    (inv : Mapped s.dmem J.base (J.sz * J.n) → J.base.toNat + J.sz * J.n < 2 ^ 64 → (∀ o k, o + k + 48 ≤ recFrame → NoWrap (fr m0 o) k) → (∀ p, J.Out p → ¬ J.Reads p) → J.ChunkInv s.dmem) (hpos : 0 < J.n) (small : tasks J < 2 ^ 62) :
    ChunkBody C m0 recFrame own ts J s := by
  have H := home_of hE hI htb
  have hS : recFrame ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]
  have nw : ∀ o k, o + k + 48 ≤ recFrame → NoWrap (fr m0 o) k := fun o k ho ↦ by unfold NoWrap; rw [fn o (by omega)]; omega
  have outO : ∀ q, J.Out q → InRange bb.1 bb.2 q := fun q hq ↦ by rw [hb]; exact Nat.lt_of_lt_of_le hq hbn
  have low : ∀ x ∈ Fs, ∀ q, InRange (fr m0 x.1) x.2 q → FrLow m0 recFrame q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 recFrame) q := fun x hx q hq ↦ by
    have h1 := List.all_eq_true.mp hFs x hx
    rw [Bool.and_eq_true, Nat.ble_eq] at h1
    obtain ⟨h1, h2⟩ := h1
    rw [inRange_iff (nw _ _ (by omega)), fn _ (by omega)] at hq
    refine ⟨by unfold FrLow; omega, fun ⟨y, hy, hy'⟩ ↦ ?_⟩
    have h3 := List.all_eq_true.mp h2 y hy
    rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at h3
    have hy' : InRange (fr m0 y.1) y.2 q := hy'
    rw [inRange_iff (nw _ _ h3.1), fn _ (by omega)] at hy'
    omega
  have hl := own_live h hbb
  refine ⟨hdata, fun q hq ↦ ?_, fun q hq ↦ ⟨bb, hbb, outO q hq⟩, ok, inv ?_ ?_ nw fun q ho hq ↦ ?_, hpos, small⟩
  · rcases hq with hq | hq
    · rcases hrd q hq with ⟨x, hx, hq⟩ | ⟨b, hb, -, hq⟩ | hq
      · exact .inl (low x hx q hq)
      · exact .inr (.inl ⟨b, hb, hq⟩)
      · exact .inr (.inr hq)
    · exact .inr (.inl ⟨bb, hbb, outO q hq⟩)
  · exact fun i hi ↦ L.kept _ (by rw [← hb]; exact hl.1 i (Nat.lt_of_lt_of_le hi hbn))
  · have := hl.2.2.2.2.2
    rw [← hb]; omega
  · have ho := outO q ho
    rcases hrd q hq with ⟨x, hx, hq⟩ | ⟨b, hb', hne, hq⟩ | hq
    · refine h.own_stk H hbb ho (H.stkR.mpr ?_)
      have := (low x hx q hq).1
      unfold FrLow at this
      omega
    · exact hne (own_eq h hb' hbb hq ho)
    · have hz := (ro_of hE hI).sub hsub
      obtain ⟨z1, -, z3, z4, -, -⟩ := hz.now H h hq
      obtain ⟨c1, c2, -, -⟩ := hz.free _ hq
      rcases h.own_src hbb ho with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr', hy⟩
      · exact c1 hy
      · rw [← z1] at hy
        exact not_none_of_some (hz.now H h hq).2.1 hy
      · obtain ⟨r, hr', hy⟩ := line_region hi hy
        exact c2 ⟨r, List.mem_append_left _ hr', hy⟩
      · exact c2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩

/-- A byte of a held block after the code's writes. -/
theorem lead_own (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) {b : BitVec 64 × Nat} (hb : b ∈ own) {n : Nat} (hn : n ≤ b.2) :
    ∀ q, InRange b.1 n q → s.dmem.get? q = m1.dmem.get? q := fun _ hq ↦ L.same _ (own_off H h hF ⟨b, hb, Nat.lt_of_lt_of_le hq hn⟩)

set_option maxHeartbeats 800000 in
/-- **The job of the packed weights is one of the body's.** -/
theorem packed_body (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') {ws : List E} {high : Array K} {mu : Nat} {bb wb hb : BitVec 64 × Nat} (hws : ∀ x ∈ packedPtrs m0 bb.1 wb.1 hb.1 mu ws.length, FrWord m0 x.1 x.2 s)
    (hbb : bb ∈ own) (hwb : wb ∈ own) (hhb : hb ∈ own) (ne1 : wb ≠ bb) (ne2 : hb ≠ bb) (hbn : bb.2 = 192 * ((ws.length + 7) / 8 * 2 ^ (mu - mu / 2))) (hwn : 24 * ws.length ≤ wb.2) (hhn : hb.2 = 8 * high.size) (hal : bb.1.toNat % 16 = 0)
    (hW : EsAt m1.dmem wb.1 ws) (hH : KsAt m1.dmem hb.1 high.toList) (hq0 : 0 < ws.length) (hq : ws.length ≤ 1000) (hmu : mu < 31) (hhs : high.size = ws.length * 2 ^ (mu - mu / 2)) :
    ChunkBody site60 m0 recFrame own packedRo (inducePackedJob (packedAt m0 bb.1 wb.1 hb.1) ws high mu (mu / 2)) s ∧ tasks (inducePackedJob (packedAt m0 bb.1 wb.1 hb.1) ws high mu (mu / 2)) = 2 ^ (mu - mu / 2) := by
  have H := home_of hE hI htb
  have hG : 0 < (ws.length + 7) / 8 := by omega
  have h2 := Nat.two_pow_pos (mu - mu / 2)
  have h15 : 2 ^ (mu - mu / 2) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : tasks (inducePackedJob (packedAt m0 bb.1 wb.1 hb.1) ws high mu (mu / 2)) = 2 ^ (mu - mu / 2) := chunk_count (w := (ws.length + 7) / 8) (c := 2 ^ (mu - mu / 2)) hG
  have e8 : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
  have eo : ∀ o x, fr m0 o + BitVec.ofNat 64 x = fr m0 (o + x) := fun o x ↦ (fr_off (m0 := m0) o x).symm
  have hWs : EsAt s.dmem wb.1 ws := es_agree (lead_own H h L hF hwb hwn) hW
  have hHs : KsAt s.dmem hb.1 high.toList := ks_agree (lead_own H h L hF hhb (by rw [Array.length_toList, hhn])) hH
  simp only [packedPtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hws
  obtain ⟨w608, w376, w384, w1168, w1176, w1184, w640, w3136, w3144, w3152, w3160, w3168, w136, w144, w152, w600, w552⟩ := hws
  refine ⟨body_of hE hI htb h L hF hFF packedRo_sub hbb rfl (Nat.le_of_eq hbn.symm) (Fs := packedFr) (by decide +kernel) (fun q hq ↦ ?_) rfl (inducePacked_ok _ _ _ _ _) (fun mp ft nw ap ↦ ?_) (Nat.mul_pos hG h2) (by rw [ht]; omega), ht⟩
  · have fF : ∀ x ∈ packedFr, InRange (fr m0 x.1) x.2 q → (∃ x ∈ packedFr, InRange (fr m0 x.1) x.2 q) ∨ (∃ b ∈ own, b ≠ bb ∧ InRange b.1 b.2 q) ∨ InRegions packedRo q := fun x hx h ↦ .inl ⟨x, hx, h⟩
    rcases hq with (hq | hq | hq) | hq | hq | hq | hq | hq | hq | hq | hq
    · exact fF (608, 8) (by decide) hq
    · exact fF (376, 16) (by decide) hq
    · exact fF (1168, 24) (by decide) hq
    · exact fF (640, 8) (by decide) hq
    · exact fF (3136, 40) (by decide) hq
    · exact fF (136, 24) (by decide) hq
    · exact fF (600, 8) (by decide) hq
    · exact fF (552, 8) (by decide) hq
    · exact .inr (.inl ⟨wb, hwb, ne1, Nat.lt_of_lt_of_le hq hwn⟩)
    · exact .inr (.inl ⟨hb, hhb, ne2, Nat.lt_of_lt_of_le hq (Nat.le_of_eq hhn.symm)⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_self, hq⟩)
  · refine
      { data := w608, cl := w376, view := by show WordAt s.dmem (fr m0 376 + 8#64) 8 _; rw [e8]; exact w384
        base := w1168, widthAt := by show WordAt s.dmem (fr m0 1168 + 8#64) 8 _; rw [e8]; exact w1176
        len := by show WordAt s.dmem (fr m0 1168 + BitVec.ofNat 64 16) 8 _; rw [eo]; exact w1184
        width := hG, noWrap := ⟨nw 608 8 (by decide), nw 376 16 (by decide), nw 1168 24 (by decide)⟩, mapped := mp, fits := ft, apart := ap, src := ?_ }
    refine ⟨⟨w640, w3136, ?_, ?_, ?_, ?_, ⟨_, w136⟩, ?_, ?_, w600, w552, hWs, hHs, tab_keep hE hI h H L hF packedRo_sub tabs_mem2.1 (tabs_align2.1.trans rfl) List.mem_cons_self⟩,
      ⟨nw 640 8 (by decide), nw 3136 40 (by decide), nw 136 24 (by decide), nw 600 8 (by decide), nw 552 8 (by decide)⟩, hq0, hhs, by omega, by omega, hal⟩
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 8) 8 _; rw [eo]; exact w3144
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 16) 8 _; rw [eo]; exact w3152
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 24) 8 _; rw [eo]; exact w3160
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 32) 8 _; rw [eo]; exact w3168
    · show WordAt s.dmem (fr m0 136 + BitVec.ofNat 64 8) 8 _; rw [eo]; exact w144
    · show WordAt s.dmem (fr m0 136 + BitVec.ofNat 64 16) 8 _; rw [eo, hhs]; exact w152

set_option maxHeartbeats 800000 in
/-- **The job of the outputs is one of the body's.** -/
theorem basis_body (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') {packed : Array Weights8} {low : Array K} {mu G : Nat} {bb lb pb : BitVec 64 × Nat} (hws : ∀ x ∈ basisPtrs m0 bb.1 lb.1 pb.1 mu G, FrWord m0 x.1 x.2 s)
    (hbb : bb ∈ own) (hlb : lb ∈ own) (hpb : pb ∈ own) (ne1 : lb ≠ bb) (ne2 : pb ≠ bb) (hbn : bb.2 = 24 * 2 ^ mu) (hln : lb.2 = 8 * low.size) (hpn : pb.2 = 192 * packed.size)
    (hL : KsAt m1.dmem lb.1 low.toList) (hP : PacksAt m1.dmem pb.1 packed) (hG : 0 < G) (hmu : mu < 31) (hls : low.size = G * 8 * 2 ^ (mu / 2)) (hps : packed.size = G * 2 ^ (mu - mu / 2)) :
    ChunkBody site61 m0 recFrame own basisRo (induceBasisJob (basisAt m0 bb.1 lb.1 pb.1) packed low G mu (mu / 2)) s ∧ tasks (induceBasisJob (basisAt m0 bb.1 lb.1 pb.1) packed low G mu (mu / 2)) = 2 ^ (mu - mu / 2) := by
  have H := home_of hE hI htb
  have h2 := Nat.two_pow_pos (mu / 2)
  have h15 : 2 ^ (mu - mu / 2) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpw : 2 ^ mu = 2 ^ (mu / 2) * 2 ^ (mu - mu / 2) := by rw [← Nat.pow_add]; congr 1; omega
  have ht : tasks (induceBasisJob (basisAt m0 bb.1 lb.1 pb.1) packed low G mu (mu / 2)) = 2 ^ (mu - mu / 2) := by
    show (2 ^ mu + 2 ^ (mu / 2) - 1) / 2 ^ (mu / 2) = _
    rw [hpw]
    exact chunk_count h2
  have e8 : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
  have eo : ∀ o x, fr m0 o + BitVec.ofNat 64 x = fr m0 (o + x) := fun o x ↦ (fr_off (m0 := m0) o x).symm
  have hLs : KsAt s.dmem lb.1 low.toList := ks_agree (lead_own H h L hF hlb (by rw [Array.length_toList, hln])) hL
  have hPs : PacksAt s.dmem pb.1 packed := packs_agree (lead_own H h L hF hpb (Nat.le_of_eq hpn.symm)) hP
  simp only [basisPtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hws
  obtain ⟨w640, w608, w616, w1168, w1176, w1184, w744, w3136, w3144, w3152, w3160, w256, w264, w272, w456, w960, w968, w976, w952⟩ := hws
  refine ⟨body_of hE hI htb h L hF hFF basisRo_sub hbb rfl (Nat.le_of_eq hbn.symm) (Fs := basisFr) (by decide +kernel) (fun q hq ↦ ?_) rfl (induceBasis_ok _ _ _ _ _ _) (fun mp ft nw ap ↦ ?_) (Nat.two_pow_pos mu) (by rw [ht]; omega), ht⟩
  · have fF : ∀ x ∈ basisFr, InRange (fr m0 x.1) x.2 q → (∃ x ∈ basisFr, InRange (fr m0 x.1) x.2 q) ∨ (∃ b ∈ own, b ≠ bb ∧ InRange b.1 b.2 q) ∨ InRegions basisRo q := fun x hx h ↦ .inl ⟨x, hx, h⟩
    rcases hq with (hq | hq | hq) | hq | hq | hq | hq | hq | hq | hq | hq | hq
    · exact fF (640, 8) (by decide) hq
    · exact fF (608, 16) (by decide) hq
    · exact fF (1168, 24) (by decide) hq
    · exact fF (744, 8) (by decide) hq
    · exact fF (3136, 32) (by decide) hq
    · exact fF (256, 24) (by decide) hq
    · exact fF (456, 8) (by decide) hq
    · exact fF (960, 24) (by decide) hq
    · exact fF (952, 8) (by decide) hq
    · exact .inr (.inl ⟨lb, hlb, ne1, Nat.lt_of_lt_of_le hq (Nat.le_of_eq hln.symm)⟩)
    · exact .inr (.inl ⟨pb, hpb, ne2, Nat.lt_of_lt_of_le hq (Nat.le_of_eq hpn.symm)⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_self, hq⟩)
  · refine
      { data := w640, cl := w608, view := by show WordAt s.dmem (fr m0 608 + 8#64) 8 _; rw [e8]; exact w616
        base := w1168, widthAt := by show WordAt s.dmem (fr m0 1168 + 8#64) 8 _; rw [e8]; exact w1176
        len := by show WordAt s.dmem (fr m0 1168 + BitVec.ofNat 64 16) 8 _; rw [eo]; exact w1184
        width := h2, noWrap := ⟨nw 640 8 (by decide), nw 608 16 (by decide), nw 1168 24 (by decide)⟩, mapped := mp, fits := ft, apart := ap, src := ?_ }
    refine ⟨⟨w744, w3136, ?_, ?_, ?_, ⟨_, w256⟩, ?_, ?_, ?_, ⟨_, w960⟩, ?_, ?_, w952, hLs, hPs, tab_keep hE hI h H L hF basisRo_sub tabs_mem2.2 (tabs_align2.2.trans rfl) List.mem_cons_self⟩,
      ⟨nw 744 8 (by decide), nw 3136 32 (by decide), nw 256 24 (by decide), nw 456 8 (by decide), nw 960 24 (by decide), nw 952 8 (by decide)⟩, hG, by rw [hls, Nat.mul_comm G 8], hps, by omega⟩
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 8) 8 _; rw [eo]; exact w3144
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 16) 8 _; rw [eo]; exact w3152
    · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 24) 8 _; rw [eo]; exact w3160
    · show WordAt s.dmem (fr m0 256 + BitVec.ofNat 64 8) 8 _; rw [eo]; exact w264
    · show WordAt s.dmem (fr m0 256 + BitVec.ofNat 64 16) 8 _; rw [eo, hls]; exact w272
    · show WordAt s.dmem (fr m0 456) 8 (8 * G); rw [Nat.mul_comm 8 G]; exact w456
    · show WordAt s.dmem (fr m0 960 + BitVec.ofNat 64 8) 8 _; rw [eo]; exact w968
    · show WordAt s.dmem (fr m0 960 + BitVec.ofNat 64 16) 8 _; rw [eo, hps]; exact w976

end

#guard_axioms siteRo_of
#guard_axioms packed_body
#guard_axioms basis_body

end

end ProverAsm.Whir.Rec.Weights
