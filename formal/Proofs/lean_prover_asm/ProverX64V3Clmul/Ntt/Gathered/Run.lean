module

public import ProverX64V3Clmul.Ntt.Gathered.Basic

/-!
# `GatheredPass::run`'s task closure: the claim along its steps

- `Ok.rsI_mapped`, `Ok.kept_safe`: the job's regions are data memory; a byte of them, of the window, of the claim's
  stack or of worker `0`'s cell is none of the memory the runtime could change at the entry.
- `Ok.line_rt`: a byte of the lines is such memory, data memory now, no GOT slot's.
- `Ok.runG_inv`: the job's invariant holds along the claim (`GaInv.congr`: the regions but the window keep their
  entry bytes, `Ok.runG_rsI`).
- `Ok.runG_step`: a step that writes only the claim's stack, the lines and the window keeps the claim, given the
  window's cells after it; `Ok.runG_stack` (the stack and the lines alone).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (ScrCtx RtIn RtNow RtFacts ScratchF inScratch_cell)
open ProverX64V3Clmul.Ntt.Transform (GaInv gaInvR gaJobRs gaJob gaBatch gaMsgR)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one usize_mapped usize_mapped0 some_none)

set_option Elab.async false

public section

/-- **Every byte of the job's regions but the window is data memory** under its invariant. -/
theorem gaInv_mapped [Kraken.Labels] {gp : Gathered} {src : GSrc} {stream : Bool} {msg : Array K}
    {env pass win ntt basep w ev tb : BitVec 64} {d : DataMem}
    (h : GaInv gp src stream msg env pass win ntt basep w ev tb d) {q : BitVec 64}
    (hq : InRegions (gaInvR gp src env pass win ntt basep ev tb) q) : (d.get? q).isSome := by
  obtain ⟨⟨e0, e8, e16, e24, eb, -, -, hpm, ⟨w0, w8, w16, w24, w32, -, -, -⟩⟩,
    ⟨⟨hnv, hnk⟩, hnv2, hnk2⟩, htab, htls, hmsg⟩ := h
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨e, hi'⟩ := inRange_base hin
  rw [← e]
  generalize (q - r.1).toNat = i at hi'
  have ksM : ∀ {a : BitVec 64} {xs : List K}, KsAt d a xs → i < 8 * xs.length →
      (d.get? (a + BitVec.ofNat 64 i)).isSome := fun h hl ↦ by
    rw [h.2 i (by rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes])]
    rfl
  simp only [gaInvR, nttRegions, tlsIndexRegions, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | hr) | rfl) | hr)
  · simp only at hi'
    by_cases h8 : i < 8
    · exact usize_mapped0 e0 h8
    by_cases h16 : i < 16
    · exact usize_mapped e8 (by omega) h16
    by_cases h24 : i < 24
    · exact usize_mapped e16 (by omega) h24
    · exact usize_mapped e24 (by omega) (by omega)
  · exact hpm i hi'
  · have h33 : i < 33 := hi'
    by_cases h8 : i < 8
    · exact usize_mapped0 w0 h8
    by_cases h16 : i < 16
    · exact usize_mapped w8 (by omega) h16
    by_cases h24 : i < 24
    · exact usize_mapped w16 (by omega) h24
    by_cases h32 : i < 32
    · exact usize_mapped w24 (by omega) h32
    · obtain rfl : i = 32 := by omega
      have := w32 0 (by decide)
      rwa [show off win 32 + BitVec.ofNat 64 0 = win + BitVec.ofNat 64 32 from BitVec.add_zero _] at this
  · exact usize_mapped0 eb hi'
  · -- the table's two `Vec`s, `nttBytes` bytes
    obtain ⟨c1, u0, u8, u16, -⟩ := hnv
    obtain ⟨c2, v0, v8, v16, -⟩ := hnv2
    rw [show ∀ a : BitVec 64, off (off a 24) 8 = off a 32 from fun a ↦ off_add a 24 8] at v8
    rw [show ∀ a : BitVec 64, off (off a 24) 16 = off a 40 from fun a ↦ off_add a 24 16] at v16
    have h48 : i < 48 := hi'
    by_cases h8 : i < 8
    · exact usize_mapped0 u0 h8
    by_cases h16 : i < 16
    · exact usize_mapped u8 (by omega) h16
    by_cases h24 : i < 24
    · exact usize_mapped u16 (by omega) h24
    by_cases h32 : i < 32
    · exact usize_mapped v0 (by omega) h32
    by_cases h40 : i < 40
    · exact usize_mapped v8 (by omega) h40
    · exact usize_mapped v16 (by omega) (by omega)
  · exact ksM hnk hi'
  · exact ksM hnk2 (by rw [ProverX64V3Clmul.Ntt.Transform.length_nttTables', ← Nat.mul_assoc]; exact hi')
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    show (d.get? (addrOf t.1 + BitVec.ofNat 64 i)).isSome
    rw [htab t ht i hi']
    rfl
  · exact htls.1 i hi'
  · cases src with
    | lanes m len nL =>
      simp only [gaMsgR, List.mem_singleton] at hr
      subst hr
      exact ksM hmsg.1 (by rw [Array.length_toList, hmsg.2]; exact hi')
    | _ => simp [gaMsgR] at hr

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

theorem Ok.rsI_mapped {p : BitVec 64} (hp : InRegions x.rsI p) : (x.m0.dmem.get? p).isSome := gaInv_mapped hx.inv hp

theorem Ok.win_map {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : (x.m0.dmem.get? p).isSome := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact hx.win_mapped _ hi

omit hx in
/-- A byte off the runtime, its lines and unmapped memory at the entry is none it could change. -/
theorem not_rtMem {p : BitVec 64} (hm : (x.m0.dmem.get? p).isSome) (ho : OffRt x.σ0 x.T x.tbs x.off x.lines p) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ho.1 h
  · exact some_none hm h
  · exact ho.2.2 i hi (.inr h)

theorem Ok.stack_rtMem {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p :=
  not_rtMem (hx.stack_mapped hp) (hx.offRt p (.inr hp))

theorem Ok.win_rtMem {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p :=
  not_rtMem (hx.win_map hp) (hx.offRt p (.inl (win_rs hp)))

theorem Ok.rsI_rtMem {p : BitVec 64} (hp : InRegions x.rsI p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p :=
  not_rtMem (hx.rsI_mapped hp) (hx.offRt p (.inl (rsI_rs hp)))

theorem Ok.cell_map {p : BitVec 64} (hp : InRange x.cell0 scratchCellBytes p) : (x.m0.dmem.get? p).isSome := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact (hx.tls 0 hx.T_pos).1.2.2.2.2.2.2.2.2.1 _ hi

theorem Ok.cell_nw : NoWrap x.cell0 scratchCellBytes := (hx.tls 0 hx.T_pos).1.2.2.2.2.2.2.2.2.2

theorem Ok.cell_rtMem {p : BitVec 64} (hp : InRange x.cell0 scratchCellBytes p) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ((hx.tls 0 hx.T_pos).2.2.2.1 p hp).1 h
  · exact some_none (hx.cell_map hp) h
  · by_cases hi0 : i = 0
    · subst hi0; exact ((hx.tls 0 hx.T_pos).2.2.2.1 p hp).2 h
    · exact (hx.tls 0 hx.T_pos).2.2.1 i hi (Ne.symm hi0) p (.inl hp) (.inr h)

theorem Ok.cell_stack {p : BitVec 64} (hp : InRange x.cell0 scratchCellBytes p) : ¬ scratchRet x.m0 x.S p :=
  fun h ↦ (hx.offRt p (.inr h)).2.2 0 hx.T_pos (.inl hp)

theorem Ok.cell_rs {p : BitVec 64} (hp : InRange x.cell0 scratchCellBytes p) : ¬ InRegions x.rs p :=
  fun h ↦ (hx.offRt p (.inl h)).2.2 0 hx.T_pos (.inl hp)

/-- **A byte of the lines**: memory the runtime could change at the entry, data memory now, no GOT slot's. -/
theorem Ok.line_rt {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f) {p : BitVec 64}
    (hp : InRange (lineBlock l).1 (lineBlock l).2 p) :
    RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ (d.dmem.get? p).isSome ∧ GotApart p 1 := by
  obtain ⟨σ, hrt, hF, -, hR, -⟩ := h
  have hR0 := hR.2.1 0 hx.T_pos p
  rw [show x.scr.linesW l 0 = l from ScrCtx.linesW_self (x := x.scr) (l := l)] at hR0
  refine ⟨hR0 hp, ?_, (RtIn.linesOff hrt hR hx.T_pos hp).2.1⟩
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact hF.2.2.2.2.2.2.2.1 _ hi

/-- A byte the claim owns is none the claim's writes but the frame's and the cell's change. -/
theorem Ok.wr_rsI {p : BitVec 64} (hp : InRegions x.rsI p) : ¬ x.Wr p := by
  rintro (h | h | h | h)
  · exact hx.rsI_stack hp (hx.scratch_ret h)
  · exact hx.cell_rs h (rsI_rs hp)
  · exact hx.win_rsI h hp
  · exact hx.rsI_rtMem hp h

/-- **The job's regions but the window hold their entry bytes** along the claim. -/
theorem Ok.runG_rsI {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) {p : BitVec 64} (hp : InRegions x.rsI p) : d.dmem.get? p = x.m0.dmem.get? p :=
  h.wr p (hx.wr_rsI hp)

/-- **The job's invariant along the claim.** -/
theorem Ok.runG_inv {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) : x.Inv d.dmem :=
  GaInv.congr hx.inv (fun _ hp ↦ hx.runG_rsI h hp) fun _ _ hm ↦ h.kept _ hm

/-- **The runtime under a write** on the claim's stack, in the lines and in the window. -/
theorem Ok.rtIn_step {l : BitVec 64 × Nat} {len f : Nat} {d d' : MachineData} (h : RtIn x.scr d l len f)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.S p ∨ InRange (lineBlock l).1 (lineBlock l).2 p ∨
      InRange x.w (8 * x.len) p) : RtIn x.scr d' l len f := by
  have hsc := hx.scr
  have h0 := hx.T_pos
  have hline := fun p (hp : InRange (lineBlock l).1 (lineBlock l).2 p) ↦ hx.line_rt h hp
  obtain ⟨σ, hrt, hF, hot, hR, hh⟩ := h
  have ownRt : ∀ p, σ.own p → RtMem x.σ0 x.T x.lines x.m0.dmem p := hR.2.2.2.1
  have notOwn : ∀ p, W p → ¬ σ.own p := fun p hp hown ↦ by
    rcases hW p hp with h | h | h
    · exact hx.stack_rtMem h (ownRt p hown)
    · exact (RtIn.linesOff hrt hR h0 h).1 hown
    · exact hx.win_rtMem h (ownRt p hown)
  have cellNot : ∀ i < x.T, ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p → ¬ W p := by
    intro i hi p hc hw
    rcases hW p hw with h | h | h
    · exact (hx.offRt p (.inr h)).2.2 i hi (.inl hc)
    · exact ((RtIn.linesOff hrt hR h0 h).2.2 i hi).1 hc
    · exact (hx.offRt p (.inl (win_rs h))).2.2 i hi (.inl hc)
  refine ⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ notOwn p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun s hs' i hi hw ↦ ?_⟩,
    hF.of_sameOutside hk hs fun i hi hw ↦ cellNot 0 h0 _ (inRange_add' hi) hw,
    fun i hi hi0 ↦ (hot i hi hi0).of_sameOutside hk hs fun j hj _ hw ↦ cellNot i hi _ (inRange_add' hj) hw, hR,
    hh.frame hs fun p hw hu ↦ ?_⟩
  · rcases hW _ hw with h | h | h
    · exact hx.stack_got h hs' hi rfl
    · exact (hline _ h).2.2 s hs' i hi (inRange_one.mpr rfl)
    · exact hx.rs_got (win_rs h) hs' hi rfl
  · have hun : (x.m0.dmem.get? p).isNone := hu
    rcases hW p hw with h | h | h
    · exact (some_none (hx.stack_mapped h) hun).elim
    · exact (hline p h).2.1
    · exact (some_none (hx.win_map h) hun).elim

/-- **A step of the claim** that writes its stack, the lines and the window: the claim continues, the cells `D'` done
as the window says after it. -/
theorem Ok.runG_step {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d d' : MachineData}
    (h : x.RunG D l len f d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratch x.m0 x.S p ∨ InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p)
    (hwin : x.Win D' d'.dmem) (hdf : d'.df = false) : x.RunG D' l len f d' :=
  ⟨hx.rtIn_step h.rtIn hk hs fun p hp ↦ (hW p hp).imp_left hx.scratch_ret, h.kept.trans hk, hwin,
    (h.wr.trans hs).mono fun p hp ↦ hp.elim id fun hw ↦ (hW p hw).elim .inl fun h' ↦
      h'.elim (fun h' ↦ .inr (.inr (.inr (hx.line_rt h.rtIn h').1))) fun h' ↦ .inr (.inr (.inl h')), hdf⟩

omit [Host] hx in
/-- The window's cells move to memory that agrees on the window. -/
theorem Win.of_agree {D : Nat → Nat → Prop} {d d' : DataMem} (h : x.Win D d)
    (hag : ∀ p, InRange x.w (8 * x.len) p → d'.get? p = d.get? p) : x.Win D d' := by
  have hin : ∀ {i l j : Nat}, i < x.gp.held → l < x.n → j < 8 →
      InRange x.w (8 * x.len) (winAddr x.w x.n x.gp.firstRow (x.gp.firstRow + i) l + BitVec.ofNat 64 j) :=
    fun {i l j} hi hl hj ↦ by
      have hle : (i + 1) * x.n ≤ x.gp.held * x.n := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at hle
      rw [winAddr, Nat.add_sub_cancel_left, off_add]
      exact inRange_add' (by unfold GArgs.len; omega)
  intro i hi l hl
  have hlen : ∀ k : K, k.toBytes.length = 8 := fun k ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  exact ⟨fun hd j hj ↦ (hag _ (hin hi hl (by rw [hlen] at hj; exact hj))).trans ((h i hi l hl).1 hd j hj),
    fun hd j hj ↦ (hag _ (hin hi hl (by rw [hlen] at hj; exact hj))).trans ((h i hi l hl).2 hd j hj)⟩

omit [Host] hx in
/-- The done cells named otherwise, the same in the window. -/
theorem Win.congr {D D' : Nat → Nat → Prop} {d : DataMem} (h : x.Win D d)
    (hD : ∀ i < x.gp.held, ∀ l < x.n, D (x.gp.firstRow + i) l ↔ D' (x.gp.firstRow + i) l) : x.Win D' d :=
  fun i hi l hl ↦ ⟨fun hd ↦ (h i hi l hl).1 ((hD i hi l hl).mpr hd), fun hd ↦ (h i hi l hl).2 fun h' ↦
    hd ((hD i hi l hl).mp h')⟩

omit hx in
theorem RunG.congr {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d)
    (hD : ∀ i < x.gp.held, ∀ l < x.n, D (x.gp.firstRow + i) l ↔ D' (x.gp.firstRow + i) l) : x.RunG D' l len f d :=
  ⟨h.rtIn, h.kept, h.win.congr hD, h.wr, h.df⟩

/-- A byte of the lines is none of the window's. -/
theorem Ok.line_win {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f) {p : BitVec 64}
    (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : ¬ InRange x.w (8 * x.len) p :=
  fun hw ↦ hx.win_rtMem hw (hx.line_rt h hp).1

/-- **A step that writes only the claim's stack and the lines** keeps the claim. -/
theorem Ok.runG_stack {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d d' : MachineData}
    (h : x.RunG D l len f d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratch x.m0 x.S p ∨ InRange (lineBlock l).1 (lineBlock l).2 p) (hdf : d'.df = false) :
    x.RunG D l len f d' :=
  hx.runG_step h hk hs (fun p hp ↦ (hW p hp).imp_right .inl)
    (h.win.of_agree fun p hp ↦ hs p fun hw ↦ (hW p hw).elim (fun h' ↦ hx.win_stack hp (hx.scratch_ret h'))
      fun h' ↦ hx.line_win h.rtIn h' hp) hdf

/-- **The window at the entry**: no cell done. -/
theorem Ok.win_start : x.Win D0 x.m0.dmem := by
  intro i hi l hl
  refine ⟨fun h ↦ h.elim, fun _ j hj ↦ ?_⟩
  have hj8 : j < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hj
  have hle : (i + 1) * x.n ≤ x.gp.held * x.n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hle
  have hmap : Mapped x.m0.dmem (winAddr x.w x.n x.gp.firstRow (x.gp.firstRow + i) l) 8 := fun u hu ↦ by
    rw [winAddr, Nat.add_sub_cancel_left, off_add]
    exact hx.win_mapped _ (by unfold GArgs.len; omega)
  rw [ProverX64V3Clmul.Ntt.HandOver.byte_of_wordOf hmap hj8, ← List.getElem?_eq_getElem hj]
  rfl

/-- **The claim from the scratch's runtime fact**: `RtIn`, and memory the entry's but on the claim's stack, in the
cell and in the memory the runtime could change at the entry. -/
theorem Ok.runG_of {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f)
    (hk : Kept x.m0.dmem d.dmem) (hs : SameOutside x.m0.dmem d.dmem fun p ↦ scratch x.m0 x.S p ∨
      InRange x.cell0 scratchCellBytes p ∨ RtMem x.σ0 x.T x.lines x.m0.dmem p) (hdf : d.df = false) :
    x.RunG D0 l len f d :=
  ⟨h, hk, hx.win_start.of_agree fun p hp ↦ hs p fun hw ↦ by
      rcases hw with h' | h' | h'
      · exact hx.win_stack hp (hx.scratch_ret h')
      · exact hx.cell_rs h' (win_rs hp)
      · exact hx.win_rtMem hp h',
    hs.mono fun p hp ↦ hp.imp_right fun h' ↦ h'.imp_right .inr, hdf⟩

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
