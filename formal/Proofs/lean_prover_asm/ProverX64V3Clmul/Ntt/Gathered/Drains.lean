module

public import ProverX64V3Clmul.Ntt.Gathered.CutSeg
public import ProverX64V3Clmul.Ntt.Gathered.StreamWalks
public import ProverX64V3Clmul.Ntt.Gathered.PieceWalks

/-!
# `GatheredPass::run`'s task closure: the ten drains

`Ok.s364` to `Ok.s1488`: the drains' fields of `Iface.Inner`, a group's cells of the window done from its buffer.
`Ok.scrBf`, `Ok.stgBf`: the scratch's and the stage's groups in the lines.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunClosure0 (code)
open ProverX64V3Clmul.Ntt.Transform (gaBatch)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

namespace GCtx

section
variable {x : GCtx}

/-- The stage's words, when the pass uses it. -/
theorem stageLen_eq {W : Nat} (h : x.usesStage = true) (hW : x.width = W) : x.stageLen = 2 ^ x.gp.g * W := by
  unfold GArgs.stageLen GArgs.group
  rw [ite_eq_left h, hW]

/-- The scratch's words, without a stage or with a block after the first. -/
theorem scratchLen_eq {W b : Nat} (hb : b < x.hiB) (h : x.usesStage = false ∨ x.gp.firstBlock < b) (hW : x.width = W) :
    x.scratchLen = 2 ^ x.gp.g * W := by
  unfold GArgs.scratchLen GArgs.group
  unfold GArgs.hiB at hb
  rw [hW, ite_eq_left]
  rcases h with h | h
  · rw [h]; rfl
  · rw [decide_eq_true (show 1 < x.nB by omega)]; simp

theorem width_u (h : x.src.staged = false) : x.width = x.n := by unfold GArgs.width; rw [h]; rfl
theorem width_s (h : x.src.staged = true) : x.width = 64 := by unfold GArgs.width; rw [h]; rfl
theorem stage_s (h : x.src.staged = true) : x.usesStage = true := by unfold GArgs.usesStage; rw [h]; rfl
theorem stage_i (h : x.src = .inPlace) : x.usesStage = true := by unfold GArgs.usesStage; rw [h]; rfl
theorem stage_r (h : x.src = .replicas) : x.usesStage = false := by unfold GArgs.usesStage; rw [h]; rfl

/-- A block of the window. -/
theorem mem_blk {b : Nat} (h1 : x.gp.firstBlock ≤ b) (h2 : b < x.hiB) : b ∈ x.gp.blocks :=
  (x.gp.mem_blocks b).mpr ⟨h1, h2⟩

end

section
variable [Host] {x : GCtx} (hx : x.Ok) {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {g : Nat → BitVec 64}
include hx

/-- A task's residue. -/
theorem Ok.res_lt {t : Nat} (h : t < x.c.stop) (hs : x.src.staged = false) : t < x.gp.step := by
  have := hx.claim.2.1
  have e : x.job.tasks = x.gp.step / gaBatch x.src := rfl
  rw [e, gaBatch, hs] at this
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_one] at this
  omega

/-- A staged task's batch. -/
theorem Ok.batch_lt {q : Nat} (h : q < x.c.stop) (hs : x.src.staged = true) : q < x.gp.step / 8 := by
  have := hx.claim.2.1
  have e : x.job.tasks = x.gp.step / gaBatch x.src := rfl
  rw [e, gaBatch, hs] at this
  simp only [↓reduceIte] at this
  omega

/-- **The stage's group.** -/
theorem Ok.stgBf {len W : Nat} {d : MachineData} (hr : x.RunG D l len busy d) (hl : x.stageLen + x.scratchLen ≤ 8 * len)
    (hv : x.Gv l g) (hu : x.usesStage = true) (hW : x.width = W) : Bf l d.dmem (g 32) (2 ^ x.gp.g * W) := by
  have h := hx.bf hr.rtIn (o := 0) (N := 2 ^ x.gp.g * W) (by rw [← stageLen_eq hu hW]; omega)
  rw [show Commit.off l.1 (8 * 0) = l.1 from BitVec.add_zero _] at h
  rw [hv.2.2.2.1]
  exact h

/-- **The scratch's group.** -/
theorem Ok.scrBf {len W b : Nat} {d : MachineData} (hr : x.RunG D l len busy d)
    (hl : x.stageLen + x.scratchLen ≤ 8 * len) (hv : x.Gv l g) (hb : b < x.hiB)
    (hu : x.usesStage = false ∨ x.gp.firstBlock < b) (hW : x.width = W) :
    Bf l d.dmem (g 33) (2 ^ x.gp.g * W) := by
  rw [hv.2.2.2.2.1]
  exact hx.bf hr.rtIn (by rw [← scratchLen_eq hb hu hW]; exact hl)

/-! ## Whole rows -/

section
variable {t b : Nat} {a : BitVec 64} {inp : Bool} {k : Nat} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}

omit [Host] hx in
/-- The stage's group after a drain. -/
theorem stgU_keep {d d' : DataMem} (h : x.StgU t b g d) (hb : Bf l d (g 32) (2 ^ x.gp.g * x.n))
    (hk : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → d'.get? p = d.get? p) : x.StgU t b g d' :=
  fun hlt i hi j hj ↦ bytesAt_move (h hlt i hi j hj) fun u hu ↦ hk _ (by
    have := mul_add_lt hi hj
    rw [off_add]
    exact hb.line _ (by omega))

/-- The claim after an unstaged drain. -/
theorem Ok.endU {len : Nat} {st' : MachineState} (h : x.DrainU inp t b l a g st.data)
    (hr : x.RunG (x.DU t (b + 1)) l len busy st.data) (hl : x.stageLen + x.scratchLen ≤ 8 * len)
    (h1 : x.RunG (x.DU t b) l len busy st'.data)
    (h2 : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) :
    x.EndU inp t b l g st'.data := by
  obtain ⟨hAt, hi, h43, -⟩ := h
  refine ⟨hAt, ?_, h43, len, h1, hl⟩
  cases inp with
  | false => exact hi
  | true =>
    exact ⟨hi.1, stgU_keep hi.2 (hx.stgBf hr hl hAt.1.2.1 (stage_i hi.1) (width_u hAt.1.2.2.2.1)) h2⟩

/-- **A streamed drain of whole rows.** -/
theorem Ok.strU (hp : Placed code k) {L : StreamSite} (C : L.Code code) (hc : strCutOk L A B = true)
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (h : x.DrainU inp t b l a g st.data) (hs : x.StrU g)
    (hb : ∀ len, x.RunG (x.DU t (b + 1)) l len busy st.data → x.stageLen + x.scratchLen ≤ 8 * len →
      Bf l st.data.dmem a (2 ^ x.gp.g * x.n)) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B (x.EndU inp t b l) g' s) st := by
  obtain ⟨hAt, hi, h43, ⟨len, hr, hl⟩, hG, h64, h62⟩ := id h
  obtain ⟨⟨hg, hv, hch, hst, ht0, ht1, h40⟩, hb1, hb2, -⟩ := hAt
  obtain ⟨hstr, h60, h61, h63, h65⟩ := hs
  have hn : x.n / 8 * 8 = x.n := Nat.div_mul_cancel (hx.geo.lines hstr)
  have hK : 0 < x.n / 8 := by have := hx.nPos; omega
  have e : 2 ^ x.gp.g * (x.n / 8) * 8 = 2 ^ x.gp.g * x.n := by rw [Nat.mul_assoc, hn]
  have ht := hx.res_lt ht1 hst
  have geo := geoU hx.gpOk (b := b) (t := t) hn hK (by decide) (mem_blk hb1 hb2) ht
  refine hx.strCut hp hA hg hr C hc hstr geo (fun q ↦ ?_) (by rw [e]; exact hb len hr hl)
    (by rw [e]; exact hG.at) (fun i _ j hj ↦ by rw [e]; exact du_step hx.gpOk ht ht0 hj) ?_
    ⟨h60, h61, ?_, h63, h64, h65⟩ fun st' h1 h2 ↦ hx.endU h hr hl h1 h2
  · show q * 8 % x.n % 8 = 0
    rw [Nat.mod_mod_of_dvd _ (hx.geo.lines hstr)]; omega
  · unfold gpassWords
    rw [hst, hstr]
    simp
  · rw [h62]
    show x.w + _ = _
    rw [show x.rowU b t 0 = b * x.gp.B + t by simp [rowU], Nat.add_zero]

/-- **A plain drain of whole rows.** -/
theorem Ok.plU (hp : Placed code k) (hcpy : MemcpySpec x.Sc) {L : PieceSite} (C : L.Code code)
    (hc : plCutOk L A B = true) (hA : At2 k x.m0 fsz x.Out NoH A P g st) (h : x.DrainU inp t b l a g st.data)
    (hs : x.PlU g) (hb : ∀ len, x.RunG (x.DU t (b + 1)) l len busy st.data → x.stageLen + x.scratchLen ≤ 8 * len →
      Bf l st.data.dmem a (2 ^ x.gp.g * x.n)) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B (x.EndU inp t b l) g' s) st := by
  obtain ⟨hAt, hi, h43, ⟨len, hr, hl⟩, hG, h64, h62⟩ := id h
  obtain ⟨⟨hg, hv, hch, hst, ht0, ht1, h40⟩, hb1, hb2, -⟩ := hAt
  obtain ⟨-, h60, h61, h66, h67, h68, h65⟩ := hs
  have e : 2 ^ x.gp.g * 1 * x.n = 2 ^ x.gp.g * x.n := by rw [Nat.mul_one]
  have ht := hx.res_lt ht1 hst
  have geo := geoU hx.gpOk (b := b) (t := t) (Nat.one_mul x.gp.numNtts) Nat.one_pos hx.nPos (mem_blk hb1 hb2) ht
  refine hx.plCut hp hA hg hr C hcpy hc geo (by rw [e]; exact hb len hr hl)
    (by rw [e]; exact hG.at) (fun i _ j hj ↦ by rw [e]; exact du_step hx.gpOk ht ht0 hj)
    ⟨by rw [Nat.one_mul]; exact h60, by rw [Nat.one_mul]; exact h61, ?_, h64, h65, h66, h67, by
      rw [Nat.one_mul]; exact h68⟩ fun st' h1 h2 ↦ hx.endU h hr hl h1 h2
  rw [h62]
  show x.w + _ = _
  rw [show x.rowU b t 0 = b * x.gp.B + t by simp [rowU], Nat.add_zero]

end

/-! ## A staged group -/

section
variable {o q b : Nat} {a : BitVec 64} {k : Nat} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}

/-- The claim after a staged drain. -/
theorem Ok.endS {len : Nat} {st' : MachineState} (h : x.DrainS o q b l a g st.data)
    (hr : x.RunG (x.DS o q (b + 1)) l len busy st.data) (hl : x.stageLen + x.scratchLen ≤ 8 * len)
    (h1 : x.RunG (x.DS o q b) l len busy st'.data)
    (h2 : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → st'.data.dmem.get? p = st.data.dmem.get? p) :
    x.P976 o q b l g st'.data := by
  obtain ⟨hAt, hi, h43, -⟩ := h
  refine ⟨hAt, fun hlt i hi' j hj ↦ ?_, h43, len, h1, hl⟩
  have hst : x.src.staged = true := hAt.1.1.2.2.2.1
  have hb := hx.stgBf hr hl hAt.1.1.2.1 (stage_s hst) (width_s hst)
  refine bytesAt_move (hi hlt i hi' j hj) fun u hu ↦ h2 _ ?_
  have := mul_add_lt hi' hj
  rw [off_add]
  exact hb.line _ (by omega)

/-- What the two staged drains share: the group's place. -/
theorem Ok.geoOf (h : x.DrainS o q b l a g st.data) : Geo x.gp (rowS x.gp b q) (fun y ↦ 8 * o + y % 8) 8 8 x.gp.numNtts
      ((b * x.gp.B + 8 * q - x.gp.firstRow) * x.gp.numNtts + 8 * o) ∧
    (∀ p j, x.DS o q b p j ↔ x.DS o q (b + 1) p j ∨ ∃ y < 2 ^ x.gp.g * 64, rowS x.gp b q y = p ∧ 8 * o + y % 8 = j) ∧
    g 62 = x.w + BitVec.ofNat 64 (8 * ((b * x.gp.B + 8 * q - x.gp.firstRow) * x.gp.numNtts + 8 * o)) := by
  obtain ⟨⟨⟨⟨-, -, -, hst, ho, -⟩, hq0, hq1, -⟩, hb1, hb2, -⟩, -, -, -, -, -, h62⟩ := h
  obtain ⟨hn8, h8⟩ := hx.staged hst
  have hq := hx.batch_lt hq1 hst
  refine ⟨geoS hx.gpOk h8 (mem_blk hb1 hb2) hq ?_, fun p j ↦ ds_step hx.gpOk h8 hq hq0 hq1, ?_⟩
  · have := Nat.div_mul_le_self x.n 8
    show 8 * o + 8 ≤ x.n
    omega
  · rw [h62]
    show x.w + _ = _
    rw [show x.rowU b (8 * q) 0 = b * x.gp.B + 8 * q by simp [rowU]]

/-- **A streamed drain of a staged group.** -/
theorem Ok.strS (hp : Placed code k) {L : StreamSite} (C : L.Code code) (hc : strCutOk L A B = true)
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (h : x.DrainS o q b l a g st.data) (hs : x.StrS g)
    (hb : ∀ len, x.RunG (x.DS o q (b + 1)) l len busy st.data → x.stageLen + x.scratchLen ≤ 8 * len →
      Bf l st.data.dmem a (2 ^ x.gp.g * 64)) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B (x.P976 o q b l) g' s) st := by
  obtain ⟨geo, hD, h62⟩ := hx.geoOf h
  obtain ⟨hAt, hi, h43, ⟨len, hr, hl⟩, hG, h64, -⟩ := id h
  obtain ⟨hstr, h60, h61, h63, h65⟩ := hs
  have hst : x.src.staged = true := hAt.1.1.2.2.2.1
  have e : 2 ^ x.gp.g * 8 * 8 = 2 ^ x.gp.g * 64 := by rw [Nat.mul_assoc]
  refine hx.strCut hp hA hAt.1.1.1 hr C hc hstr geo (fun q ↦ by show (8 * o + q * 8 % 8) % 8 = 0; omega)
    (by rw [e]; exact hb len hr hl)
    (by rw [e]; exact hG.at) (fun i _ j _ ↦ by rw [e]; exact hD _ _) ?_
    ⟨h60, h61, h62, h63, h64, h65⟩ fun st' h1 h2 ↦ hx.endS h hr hl h1 h2
  unfold gpassWords
  rw [hst]
  simp

/-- **A plain drain of a staged group.** -/
theorem Ok.plS (hp : Placed code k) (hcpy : MemcpySpec x.Sc) {L : PieceSite} (C : L.Code code)
    (hc : plCutOk L A B = true) (hA : At2 k x.m0 fsz x.Out NoH A P g st) (h : x.DrainS o q b l a g st.data)
    (hs : x.PlS g) (hb : ∀ len, x.RunG (x.DS o q (b + 1)) l len busy st.data → x.stageLen + x.scratchLen ≤ 8 * len →
      Bf l st.data.dmem a (2 ^ x.gp.g * 64)) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', At2 k x.m0 fsz x.Out NoH B (x.P976 o q b l) g' s) st := by
  obtain ⟨geo, hD, h62⟩ := hx.geoOf h
  obtain ⟨hAt, hi, h43, ⟨len, hr, hl⟩, hG, h64, -⟩ := id h
  obtain ⟨-, h60, h61, h66, h67, h68, h65⟩ := hs
  have e : 2 ^ x.gp.g * 8 * 8 = 2 ^ x.gp.g * 64 := by rw [Nat.mul_assoc]
  exact hx.plCut hp hA hAt.1.1.1 hr C hcpy hc geo (by rw [e]; exact hb len hr hl)
    (by rw [e]; exact hG.at) (fun i _ j _ ↦ by rw [e]; exact hD _ _)
    ⟨h60, h61, h62, h64, h65, h66, h67, h68⟩ fun st' h1 h2 ↦ hx.endS h hr hl h1 h2

end

/-! ## The ten drains -/

section
variable {k : Nat} (hp : Placed code k)
include hp

/-- The replicas' streamed drain. -/
theorem Ok.s364 : ∀ t b l, InnerSpec k x c364 (x.P364 t b l) c189 (x.EndU false t b l) := fun t b l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.strU hp cReplicas (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.2.1 h.1.2.2.1 (.inl (stage_r h.2.1)) (width_u h.1.1.2.2.2.1)

/-- The first in-place block's streamed drain. -/
theorem Ok.s730 : ∀ t l, InnerSpec k x c730 (x.P730 t l) c522 (x.EndU true t x.gp.firstBlock l) := fun t l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.strU hp cStage (by decide +kernel) hA h hs fun len hr hl ↦
    hx.stgBf hr hl h.1.1.2.1 (stage_i h.2.1.1) (width_u h.1.1.2.2.2.1)

/-- Another in-place block's streamed drain. -/
theorem Ok.s776 : ∀ t b l, InnerSpec k x c776 (x.P776 t b l) c522 (x.EndU true t b l) := fun t b l g st hA ↦ by
  obtain ⟨hb, h, hs⟩ := hA.p
  exact hx.strU hp cScratch (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.2.1 h.1.2.2.1 (.inr hb) (width_u h.1.1.2.2.2.1)

/-- A staged block's streamed drain. -/
theorem Ok.s1319 : ∀ o q b l, InnerSpec k x c1319 (x.P1319 o q b l) c976 (x.P976 o q b l) := fun o q b l g st hA ↦ by
  obtain ⟨hb, h, hs⟩ := hA.p
  exact hx.strS hp cStagedScratch (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.1.2.1 h.1.2.2.1 (.inr hb) (width_s h.1.1.1.2.2.2.1)

/-- The first staged block's streamed drain. -/
theorem Ok.s1365 : ∀ o q l, InnerSpec k x c1365 (x.P1365 o q l) c976 (x.P976 o q x.gp.firstBlock l) :=
  fun o q l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.strS hp cStagedStage (by decide +kernel) hA h hs fun len hr hl ↦
    hx.stgBf hr hl h.1.1.1.2.1 (stage_s h.1.1.1.2.2.2.1) (width_s h.1.1.1.2.2.2.1)

variable (hcpy : MemcpySpec x.Sc)
include hcpy

/-- The replicas' plain drain. -/
theorem Ok.s431 : ∀ t b l, InnerSpec k x c431 (x.P431 t b l) c189 (x.EndU false t b l) := fun t b l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.plU hp hcpy cPlReplicas (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.2.1 h.1.2.2.1 (.inl (stage_r h.2.1)) (width_u h.1.1.2.2.2.1)

/-- The first in-place block's plain drain. -/
theorem Ok.s841 : ∀ t l, InnerSpec k x c841 (x.P841 t l) c522 (x.EndU true t x.gp.firstBlock l) := fun t l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.plU hp hcpy cPlStage (by decide +kernel) hA h hs fun len hr hl ↦
    hx.stgBf hr hl h.1.1.2.1 (stage_i h.2.1.1) (width_u h.1.1.2.2.2.1)

/-- Another in-place block's plain drain. -/
theorem Ok.s905 : ∀ t b l, InnerSpec k x c905 (x.P905 t b l) c522 (x.EndU true t b l) := fun t b l g st hA ↦ by
  obtain ⟨hb, h, hs⟩ := hA.p
  exact hx.plU hp hcpy cPlScratch (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.2.1 h.1.2.2.1 (.inr hb) (width_u h.1.1.2.2.2.1)

/-- A staged block's plain drain. -/
theorem Ok.s1427 : ∀ o q b l, InnerSpec k x c1427 (x.P1427 o q b l) c976 (x.P976 o q b l) := fun o q b l g st hA ↦ by
  obtain ⟨hb, h, hs⟩ := hA.p
  exact hx.plS hp hcpy cPlStagedScratch (by decide +kernel) hA h hs fun len hr hl ↦
    hx.scrBf hr hl h.1.1.1.2.1 h.1.2.2.1 (.inr hb) (width_s h.1.1.1.2.2.2.1)

/-- The first staged block's plain drain. -/
theorem Ok.s1488 : ∀ o q l, InnerSpec k x c1488 (x.P1488 o q l) c976 (x.P976 o q x.gp.firstBlock l) :=
  fun o q l g st hA ↦ by
  obtain ⟨h, hs⟩ := hA.p
  exact hx.plS hp hcpy cPlStagedStage (by decide +kernel) hA h hs fun len hr hl ↦
    hx.stgBf hr hl h.1.1.1.2.1 (stage_s h.1.1.1.2.2.2.1) (width_s h.1.1.1.2.2.2.1)

end

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
