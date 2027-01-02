module

public import ProverAsm.Whir.Rec.Sparse.FillData
public import ProverAsm.Whir.Rec.Sparse.Job
public import ProverAsm.Whir.Rec.Sparse.Site59
public import ProverX64V3Clmul.Whir.FillStrips.Proved
public import ProverAsm.Runtime.X64.ClaimEnds
import ProverX64V3Clmul.Whir.FillStrips.Base
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Heavy

/-!
# The sparse arm: the first pass is a job of the body (x86-64)

- `cell_off`: no byte of the frame, of a held block or of read-only data that a job has is the dispatcher's `IDS` cell.
- `fillRo`: the read-only data of the first pass. `FillHeld`: what the body has for it. `fill_bytes`: its bytes are the body's. `fill_body`: the job.
- `fillCalls`: its claims' calls of `malloc` and the state in which a failure of each is reported.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (FrLow itAt Lead own_live own_eq AllocBody SiteRo)
open ProverX64V3Clmul.Whir.FillStrips
open ProverX64V3Clmul.Whir.SumStrips (tab32)
open ProverX64V3Clmul.Whir.Chunks (TabAt)
open LeanVM.Protocol.KeccakHash (wordBytes)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The read-only data of the first pass: its two tables and its one-word constants. -/
def fillTabs : List (Label × List UInt8) := [(".LCPI688_0", lanes), (".LCPI688_6", tab32)] ++ consts.map fun c ↦ (c.1, wordBytes c.2)

def fillRo [Kraken.Labels] : List (BitVec 64 × Nat) := fillTabs.map fun t ↦ (addrOf t.1, t.2.length)

/-- The `malloc` calls of the first pass's claims, whose closure is at `kf`. -/
def fillCalls [Host] (kf : Nat) : List LibSite := [.c "malloc" (Host.addrOf (kf + 26)) VecExit, .c "malloc" (Host.addrOf (kf + 302)) VecExit, .c "malloc" (Host.addrOf (kf + 342)) VecExit]

/-- **The held blocks of the first pass**: the marks, the nonzeros, the twiddles' tables, and the buffer that it fills. -/
structure FillHeld (own : List (BitVec 64 × Nat)) (D : FillData) (o p ev tb v : BitVec 64) : Prop where
  occ : (o, D.wins) ∈ own
  nz : (p, 32 * D.nz.length) ∈ own
  evals : (ev, 8 * (nttEvals D.dim).length) ∈ own
  tables : (tb, tableBytes * D.dim) ∈ own
  stage : (v, 24 * 2 ^ D.dim) ∈ own
  ne : v ≠ o ∧ v ≠ p ∧ v ≠ ev ∧ v ≠ tb

/-- The words of the frame that the closure reads. -/
def fillWs (D : FillData) (o p v : BitVec 64) : List (Nat × Nat) :=
  [(2096, 1024), (376 + 8, o.toNat), (376 + 16, D.wins), (608 + 8, p.toNat), (608 + 16, D.nz.length), (944, 10), (936, D.dim), (456, 2 ^ D.k), (600, 16), (952, v.toNat), (2088, 2 ^ D.k * 1024)]

/-- The ranges of the frame that the closure reads. -/
def fillFr : List (Nat × Nat) := [(3136, 80), (2096, 8), (944, 8), (936, 8), (456, 8), (600, 8), (952, 8), (2088, 8), (376, 24), (608, 24), (1168, nttBytes)]

end

public section

theorem fillTabs_mem : ∀ t ∈ fillTabs, t ∈ recTables ++ calleeTables := by decide +kernel

theorem fillTabs_align : tableAlign ".LCPI688_0" = 32 ∧ tableAlign ".LCPI688_6" = 32 := by decide +kernel

theorem fillVt_mem : (sparseNttBVtableLabel, fillLabel) ∈ whirVtables := by decide +kernel

theorem fillCalls_exits [Host] (kf : Nat) : AllocExits (fillCalls kf) := fun s hs st h ↦ by
  simp only [fillCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact .inr h

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 s : MachineData} {own ts : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {F' : Nat} {o p ev tb' v : BitVec 64} {D : FillData}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The dispatcher's `IDS` cell is off a job's bytes.** -/
theorem cell_off (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 ts) (hS : recFrame ≤ S) {q : BitVec 64}
    (hq : FrLow m0 recFrame q ∨ InRegions own q ∨ InRegions ts q) : ¬ InRange cell 8 q := fun hc ↦ by
  have hp : DispatchReads pool wp T cell m0.dmem q := .inr (.inr (.inr (.inl hc)))
  have hr := H.rsp
  rcases hq with hq | ⟨b, hb, hq⟩ | hq
  · exact (H.poolByte (.inl hp)).1 (H.stkR.mpr (by unfold FrLow at hq; omega))
  · exact h.own_pool H hb hq (.inl hp)
  · exact (hro.free q hq).2.2.1 (.inl hp)

theorem fillRo_sub : ∀ r ∈ (fillRo : List (BitVec 64 × Nat)), r ∈ readOnly := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, fillTabs_mem t ht, rfl⟩))

/-- **The read-only data of the site.** -/
theorem siteRoF (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : SiteRo S σ T pool wp tb cell sc taken a.ps m0 site59.vt (Kraken.label! fillLabel) := by
  have hm := fillVt_mem
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf sparseNttBVtableLabel) vtableCall (Kraken.label! fillLabel) := hc.2.2.2.2.2.2.1 (sparseNttBVtableLabel, fillLabel) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf sparseNttBVtableLabel, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(sparseNttBVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), rfl⟩, rfl⟩)))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

/-- A table's bytes at a later state. -/
theorem ro_tab (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hsub : ∀ r ∈ ts, r ∈ readOnly) {t : Label × List UInt8} (ht : t ∈ recTables ++ calleeTables) (hr : ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ ts) :
    BytesAt s.dmem (addrOf t.1) t.2 ∧ (addrOf t.1).toNat % tableAlign t.1 = 0 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ : TableAt m0 S t := hE.pre.2.2.2.2.1.2.2.1 t ht
  refine ⟨fun i hi ↦ ?_, h2⟩
  have R := (ro_of hE hI).sub hsub
  have hq : InRegions ts (addrOf t.1 + BitVec.ofNat 64 i) := ⟨_, hr, inRange_lt' hi⟩
  obtain ⟨a1, -, -, -, -, a6⟩ := R.now H h hq
  refine (L.same _ fun hx ↦ hx.elim (fun hx ↦ a6 (H.stkR.mpr ?_)) fun hx ↦ ?_).trans (a1.trans (h1 i hi))
  · have := H.rsp
    unfold FrLow at hx
    omega
  · exact (R.free _ hq).2.2.2 hx

/-- **What the first pass reads**: words of the frame, held blocks that are not its buffer, read-only data. -/
theorem fill_bytes (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (hh : FillHeld own D o p ev tb' v) (hocc : D.occ.size = D.wins) {q : BitVec 64} (hq : fillRd (fillA m0 o p ev tb' v) D q) :
    (∃ r ∈ fillFr, InRange (fr m0 r.1) r.2 q) ∨ (InRegions own q ∧ ¬ InRange v (24 * 2 ^ D.dim) q) ∨ InRegions fillRo q := by
  have block : ∀ {b n}, (b, n) ∈ own → v ≠ b → InRange b n q → InRegions own q ∧ ¬ InRange v (24 * 2 ^ D.dim) q := fun hb hne hx ↦
    ⟨⟨_, hb, hx⟩, fun hv ↦ hne (congrArg Prod.fst (own_eq h hh.stage hb hv hx))⟩
  have fr' : ∀ {o n}, (o, n) ∈ fillFr → InRange (fr m0 o) n q → ∃ r ∈ fillFr, InRange (fr m0 r.1) r.2 q := fun hm hx ↦ ⟨_, hm, hx⟩
  have tab : ∀ {t}, t ∈ fillTabs → InRange (addrOf t.1) t.2.length q → InRegions fillRo q := fun hm hx ↦ ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hx⟩
  rcases hq with hq | ⟨b, hb, hq⟩ | ⟨b, hb, hq⟩ | hq | hq | hq | hq | hq | hq | hq | ⟨c, hc, hq⟩
  · exact .inl (fr' (o := 3136) (by simp [fillFr]) hq)
  · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl (fr' (by simp [fillFr]) hq)
  · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact .inl (fr' (by simp [fillFr]) hq)
  · exact .inl (fr' (o := 1168) (by simp [fillFr]) hq)
  · exact .inr (.inl (block hh.occ hh.ne.1 (hocc ▸ hq)))
  · exact .inr (.inl (block hh.nz hh.ne.2.1 hq))
  · exact .inr (.inl (block hh.evals hh.ne.2.2.1 hq))
  · exact .inr (.inl (block hh.tables hh.ne.2.2.2 hq))
  · exact .inr (.inr (tab (t := (".LCPI688_0", lanes)) (by simp [fillTabs]) hq))
  · exact .inr (.inr (tab (t := (".LCPI688_6", tab32)) (by simp [fillTabs]) hq))
  · exact .inr (.inr (tab (t := (c.1, wordBytes c.2)) (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)) (by rw [show (wordBytes c.2).length = 8 from NativeRustc.length_wordBytes _]; exact hq)))

/-- The bytes that the first pass reads are as at the cut in a state that the code reaches with writes to its stack and `IN_TASK`. -/
theorem fill_same (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 fillRo) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S)
    (hf : FrSame m0 recFrame frN [] m1.dmem s.dmem) (hh : FillHeld own D o p ev tb' v) (hocc : D.occ.size = D.wins) {q : BitVec 64} (hq : fillRd (fillA m0 o p ev tb' v) D q) : s.dmem.get? q = m1.dmem.get? q := by
  rcases fill_bytes h hh hocc hq with ⟨r, hr, hx⟩ | ⟨hx, -⟩ | hx
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    refine hf.fr (o := r.1) (n := r.2) rfl ?_ i hi
    simp only [fillFr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact L.same _ (own_off H h hF hx)
  · refine L.same _ fun hy ↦ hy.elim (fun hy ↦ (hro.now H h hx).2.2.2.2.2 (H.stkR.mpr ?_)) fun hy ↦ (hro.free _ hx).2.2.2 hy
    have := H.rsp
    unfold FrLow at hy
    omega

/-- **The first pass is a job of the body**, in a state `s` that the code reaches from the cut `m1` with writes to its stack and `IN_TASK` only. `src`: what the closure finds at the cut. -/
theorem fill_body {kf Q T' : Nat} {stop : MachineState → Prop} (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 fillRo) (hpf : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure1.code kf)
    (hsort : SortUsizeIn rt Q) (hb : 1136 + rt.budget ≤ Sd) (hQ : 1136 + Q ≤ Sd) (hstop : ∀ st, ClaimNull (fillCalls kf) st → stop st) (hS : recFrame + 8 ≤ S)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (hh : FillHeld own D o p ev tb' v) (hfit : D.Fit) (src : FillSrc (fillA m0 o p ev tb' v) D m1.dmem)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hf : FrSame m0 recFrame frN [] m1.dmem s.dmem) :
    AllocBody site59 rt T' sc.tbs cell m0 recFrame Sd own fillRo ⟨fr m0 3136, addrOf site59.vt, D.wins, Kraken.label! fillLabel⟩ (fillBytes (fillA m0 o p ev tb' v) D) (fun _ ↦ fillRd (fillA m0 o p ev tb' v) D) (fillW (fillA m0 o p ev tb' v) D)
      (elemEff v (24 * 2 ^ D.dim) (fillW (fillA m0 o p ev tb' v) D) D.new) (fun d ↦ FillInv (fillA m0 o p ev tb' v) D d ∧ GotApart v (24 * 2 ^ D.dim)) (fun c ↦ 2 + 4 * (c.stop - c.start)) (InRange v (24 * 2 ^ D.dim)) stop s := by
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := sizes hfit
  have hpow : 2 ^ D.dim ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) z4
  have hK : 24 * 2 ^ D.dim ≤ 18446744073709551616 := by omega
  have hst := own_live h hh.stage
  have fn : ∀ x, x ≤ recFrame → (fr m0 x).toNat = (rspOf m0).toNat - recFrame + x := fun x hx ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have nw : ∀ x n, x + n + 48 ≤ recFrame → NoWrap (fr m0 x) n := fun x n hx ↦ by unfold NoWrap; rw [fn x (by omega)]; omega
  have frb : ∀ {q}, (∃ r ∈ fillFr, InRange (fr m0 r.1) r.2 q) → FrLow m0 recFrame q ∧ ∀ x ∈ site59.frW, ¬ InRange (rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 x.1) x.2 q := fun {q} ⟨r, hr', hx⟩ ↦ by
    have hb : 200 ≤ r.1 ∧ r.1 + r.2 + 48 < recFrame := by
      simp only [fillFr, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [inRange_iff (nw _ _ (by omega)), fn _ (by omega)] at hx
    refine ⟨by unfold FrLow; omega, fun x hx' hy ↦ ?_⟩
    have hx'' : x = (48, 4) ∨ x = (16, 8) := by simpa [site59] using hx'
    have hy : InRange (fr m0 x.1) x.2 q := hy
    rcases hx'' with rfl | rfl
    · rw [inRange_iff (nw _ _ (by decide)), fn _ (by decide)] at hy
      simp only at hy
      omega
    · rw [inRange_iff (nw _ _ (by decide)), fn _ (by decide)] at hy
      simp only at hy
      omega
  have cls : ∀ {q}, fillBytes (fillA m0 o p ev tb' v) D q → FrLow m0 recFrame q ∨ InRegions own q ∨ InRegions fillRo q := fun hq ↦ by
    rcases hq with hq | hq
    · rcases fill_bytes h hh hfit.occ hq with hx | ⟨hx, -⟩ | hx
      · exact .inl (frb hx).1
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    · exact .inr (.inl ⟨_, hh.stage, hq⟩)
  have sep : ∀ {q}, InRange v (24 * 2 ^ D.dim) q → ¬ fillRd (fillA m0 o p ev tb' v) D q := fun {q} hv hq ↦ by
    rcases fill_bytes h hh hfit.occ hq with hx | ⟨-, hx⟩ | hx
    · refine h.own_stk H hh.stage hv (H.stkR.mpr ?_)
      have := (frb hx).1
      unfold FrLow at this
      omega
    · exact hx hv
    · obtain ⟨y1, y2, y3, y4, -, -⟩ := hro.now H h hx
      obtain ⟨c1, c2, -, -⟩ := hro.free _ hx
      rcases h.own_src hh.stage hv with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr', hy⟩
      · exact c1 hy
      · rw [← y1] at hy
        exact not_none_of_some y2 hy
      · obtain ⟨r, hr', hy⟩ := line_region hi hy
        exact c2 ⟨r, List.mem_append_left _ hr', hy⟩
      · exact c2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩
  have gots : GotApart v (24 * 2 ^ D.dim) := by
    have hL : Lent S 8 a.ps own m0 m1 [(v, 24 * 2 ^ D.dim)] := fun r hr ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨hst.2.1, fun q hq ↦ ⟨.inr (.inr ⟨_, hh.stage, hq⟩), fun hs ↦ h.own_stk H hh.stage hq (stk_ret H (h.callee_ret H (by omega) (by omega) hs))⟩⟩
    exact ((hL.regions H h (by omega) (by omega) (by omega) (fun r hr h0 ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact absurd (show 24 * 2 ^ D.dim = 0 from h0) (by have := Nat.two_pow_pos D.dim; omega)) (List.pairwise_singleton _ _)).1 _ List.mem_cons_self).2.2
  have he : ∀ c d, fillEff (fillA m0 o p ev tb' v) D c d = writeBytes d v (fun x ↦ if fillW (fillA m0 o p ev tb' v) D c (v + BitVec.ofNat 64 x) then (D.new (x / 24)).toBytes.getD (x % 24) 0 else (d.get? (v + BitVec.ofNat 64 x)).getD 0) (24 * 2 ^ D.dim) := fun c d ↦ by
    unfold ProverX64V3Clmul.Whir.FillStrips.fillEff
    rfl
  have hWv : ∀ c q, fillW (fillA m0 o p ev tb' v) D c q → (q - v).toNat < 24 * 2 ^ D.dim := fun _ _ hq ↦ hq.1
  have hrun := fillStripsRun kf hpf rt Sd Q T' sc.tbs False (addrOf site59.vt) cell (fillA m0 o p ev tb' v) D stop hsort hb hQ hstop
  have hw62 : D.wins < 2 ^ 62 := Nat.lt_of_le_of_lt z1 (by decide)
  refine ⟨rfl, rfl, Nat.two_pow_pos _, hw62, fun q hq ↦ ?_, fun c q hq ↦ .inl hq, fun c q hq ↦ ⟨.inr hq.1, hq.1⟩, fun q hq ↦ ⟨_, hh.stage, hq⟩,
    ClaimRunAlloc.elem (b := v) (K := 24 * 2 ^ D.dim) (W := fillW (fillA m0 o p ev tb' v) D) (new := D.new) (eff := ProverX64V3Clmul.Whir.FillStrips.fillEff (fillA m0 o p ev tb' v) D) hK hWv he hrun, ?_, fun c c' _ _ hap q hq ↦ ⟨fun hq' ↦ ?_, sep hq.1⟩, fun c d hd hm ↦ ⟨⟨hfit, ?_, ?_, fun i hi ↦ ?_, fun q hq ↦ sep hq⟩, gots⟩⟩
  · rcases hq with hq | hq
    · rcases fill_bytes h hh hfit.occ hq with hx | ⟨hx, -⟩ | hx
      · exact .inl ⟨(frb hx).1, fun ⟨x, hx1, hx2⟩ ↦ (frb hx).2 x hx1 hx2⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    · exact .inr (.inl ⟨_, hh.stage, hq⟩)
  · refine elem_conf hK hWv fun c i hi ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · exact cell_off H h hro (by omega) (.inr (.inl ⟨_, hh.stage, hq.1⟩)) (inRange_lt' hi)
    · exact cell_off H h hro (by omega) (cls (.inl hq)) (inRange_lt' hi)
  · have h1 := hq.2.1
    have h2 := hq'.2.1
    rcases hap with hap | hap <;> omega
  · refine ⟨nw 3136 80 (by decide), fun x hx ↦ ?_, fun x hx ↦ ?_, nw 1168 48 (by decide), ?_, (own_live h hh.nz).2.1, fun c hc ↦ ?_, hst.2.2.2.2.2⟩
    · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nw _ 8 (by decide)
    · simp only [fillA, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact nw _ 24 (by decide)
    · rw [hfit.occ]; exact (own_live h hh.occ).2.1
    · have := (hro.off (addrOf c.1, (wordBytes c.2).length) (List.mem_map.mpr ⟨(c.1, wordBytes c.2), List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩)).1.1
      rwa [show (wordBytes c.2).length = 8 from NativeRustc.length_wordBytes _] at this
  · exact fill_src_congr src fun q hq ↦ (hd q (.inl hq)).trans (fill_same H hro h L hF hf hh hfit.occ hq)
  · exact hm _ (.inr (inRange_lt' hi))

end

#guard_axioms fill_body
#guard_axioms siteRoF
#guard_axioms fillCalls_exits

end

end ProverAsm.Whir.Rec.Sparse
