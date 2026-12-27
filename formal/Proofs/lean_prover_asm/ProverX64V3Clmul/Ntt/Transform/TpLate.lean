module

public import ProverX64V3Clmul.Ntt.Transform.TpPool
public import ProverAsm.Runtime.PoolCarry
import ProverAsm.Heavy

/-!
# `transform`: the runtime, the pool and memory after the transpose

`Call.Late` is the record that the code after the transpose keeps: the runtime at a state `σ`, the workers' scratches
with the lines `ls`, the pool between two dispatches, memory against `transform`'s entry (`Call.LateW`), and the
output's tiles from the message at the entry. The state is not the entry's: the claims may have grown the lines, and a
worker may have started.

- `Call.InlinedT.late`, `Call.Transposed.late`: the record at 425 on the inline path and on the pool's path.
- `Call.Late.write`: the record across writes that are off all of it (`Call.Quiet`). The code's own writes are
  (`Pre.wd_quiet`).
- `Call.Late.ready`: the pool is ready for the next dispatch (`PoolReady`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmStack TCapture)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes that may differ from `transform`'s entry** after the transpose: the code's own, the window, the call's
stack, what may be released, the workers' scratches, and with two threads or more the pool's and its threads'. -/
def Call.LateW (c : Call) (it q : BitVec 64) : Prop :=
  c.WD it q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ scratchRet c.m0 c.S q ∨ c.RtGone q ∨
    InRegions (c.sc.regions c.T) q ∨ 2 ≤ c.T ∧ (InRange c.pool poolBytes q ∨ LateFree c.σ c.wp c.T c.sc.tbs q)

/-- The output's tiles in `d`, from the message at the entry. -/
def Call.TilesAt (c : Call) (d : DataMem) : Prop :=
  ∀ i < c.tcap.tiles, ∀ j < c.tcap.chunk, BytesAt d (c.tcap.outAddr i j) (c.tcap.tileBytes c.m0.dmem i j)

/-- **The runtime and memory after the transpose**, but for the `Pool`'s words; `it` is `IN_TASK`'s byte. -/
structure Call.LateC (c : Call) (it : BitVec 64) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  rt : RtAt c.rt σ d
  scratch : TlsScratch σ c.T c.sc.tbs c.sc.off ls d
  own : ∀ q, σ.own q → c.RtGone q
  lines : ∀ i < c.T, ∀ q, InRange (lineBlock (ls i)).1 (lineBlock (ls i)).2 q → c.RtGone q
  threads : SameThreads c.σ σ
  live : ∀ b ∈ c.σ.live, (∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) → b ∈ σ.live
  fresh : ∀ b ∈ σ.live, b ∉ c.σ.live → ∀ q, InRange b.1 b.2 q → c.RtGone q
  kept : KeptOff c.RtGone c.m0.dmem d
  hole : ∀ p, InHole p → Unm c.m0 p → (d.get? p).isNone
  mem : SameOutside c.m0.dmem d (c.LateW it)
  woken : 2 ≤ c.T → Woken c.T c.wp c.σ.thr c.m0.dmem d
  out : c.TilesAt d

/-- **The runtime, the pool and memory after the transpose.** -/
structure Call.Late (c : Call) (it : BitVec 64) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  core : c.LateC it σ ls d
  words : 2 ≤ c.T → PoolWords c.pool c.wp c.T d

/-- **A byte that `Call.LateC` does not speak of**: a write there keeps the record. -/
structure Call.Quiet (c : Call) (it q : BitVec 64) : Prop where
  gone : ¬ c.RtGone q
  got : GotApart q 1
  scr : ¬ InRegions (c.sc.regions c.T) q
  window : ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q
  array : 2 ≤ c.T → ¬ InRange c.wp (workerBytes * c.T) q
  late : c.LateW it q

end

end

public section

section
variable [Host] {k : Nat} {c : Call} {Sc S S' : Nat} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {d d' : DataMem}

/-! ## The entry's bytes -/

/-- **A byte of the pool or its threads** at the entry is off the stack, none of the runtime's, in no GOT slot, in no
worker's scratch and not in the source's record. -/
theorem Pre.pool_off (hp : Pre c) {q : BitVec 64}
    (h : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      ¬ InRange (reg c.m0 .r8) 32 q := by
  obtain ⟨-, rs, hsrc, hSA⟩ := hp.sharedApart
  obtain ⟨h1, h2, h3, h4⟩ := hSA.2.2.2.1 q h
  exact ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ => h4 ⟨r, List.mem_append_left _ hr, hx⟩,
    fun hx => h4 ⟨_, List.mem_append_right _ hsrc, hx⟩⟩

omit [Host] in
/-- A worker's line is one of the scratches' regions. -/
theorem line_region {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (hq : InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q) : InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩

omit [Host] in
/-- A worker's cell is one of the scratches' regions. -/
theorem cell_region {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (hq : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) : InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩

omit [Host] in
/-- A byte that is none of the runtime's, data memory and in no worker's scratch is not released. -/
theorem not_gone {q : BitVec 64} (h1 : ¬ c.σ.own q) (h2 : (c.m0.dmem.get? q).isSome)
    (h3 : ¬ InRegions (c.sc.regions c.T) q) : ¬ c.RtGone q := by
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h2 hx
  · exact h3 (line_region hi hx)

/-- **The call's stack is not released.** -/
theorem Pre.stk_gone (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) :
    ¬ c.RtGone q :=
  not_gone (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq) fun hx => hs.scr q hx hq

/-- The window's bytes, as the record needs them. -/
theorem Pre.window_quiet (hp : Pre c) (hin : c.InlShared it) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : ¬ c.RtGone q ∧ ¬ scratchRet c.m0 c.S q := by
  obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
  obtain ⟨h1, h2, -, h4, -, -, h7⟩ := hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  exact ⟨not_gone h2 h7 h4, h1⟩

/-- The bytes that a dispatch reads are data memory at the entry. -/
theorem Pre.reads_some (hp : Pre c) {q : BitVec 64} (hq : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) :
    (c.m0.dmem.get? q).isSome := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  exact PoolReady.reads_mapped hPR (.inl hq)

/-- **The bytes that a ready pool fixes** are the entry's after the transpose. -/
theorem Pre.fixed_off (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it) {q : BitVec 64}
    (hq : PoolFixed c.T c.wp c.cell q) : ¬ c.LateW it q := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := by
    rcases hq with (hq | hq | hq) | hq | ⟨hT, hq⟩
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact .inl ⟨hT, .inr (.inl (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))))⟩
  obtain ⟨h1, h2, -, h4, h5⟩ := hp.pool_off (.inl hr)
  rintro ((hx | hx | hx) | hx | hx | hx | hx | ⟨hT, hx⟩)
  · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
  · exact h5 (Nat.lt_of_lt_of_le hx (by decide))
  · exact hsh.1 q (.inl hr) (eq_one hx)
  · exact (hp.window_off hin hx).1 (.inl hr)
  · exact h1 hx
  · exact not_gone h2 (hp.reads_some hr) h4 hx
  · exact h4 hx
  · have PP := hPR.1.2.1 hT
    have hA := ProverX64V3Clmul.Runtime.PoolAt.array PP.pool
    have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := hA.2
    rcases hx with hx | hx | ⟨i, h0, hi, hx⟩
    · rcases hq with hq | hq | ⟨-, hq⟩
      · exact (PP.statics q ⟨hT, .inl hx⟩).1 hq
      · exact (PP.statics q ⟨hT, .inl hx⟩).2 hq
      · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers
          (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2 hA.2
          (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega))) hx
    · obtain ⟨-, l2, l3, l4⟩ := hPR.2.2.1 hT q hx
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact l3 hq
      · exact l4 hq
      · exact l2 (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega)))
    · have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := hx
      rw [po_in (by decide) (by omega)] at hx
      have ha : InRange c.wp (workerBytes * c.T) q := by
        show InRange c.wp (24 * c.T) q
        rw [NativeRustcX64.Sym.inRange_iff hnw]
        omega
      rcases hq with hq | hq | ⟨-, hq⟩
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).1 hq
      · exact (PP.statics q ⟨hT, .inr (.inl ha)⟩).2 hq
      · have hq : InRange c.wp 24 q := hq
        rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
        omega

/-- **The code's own writes are quiet**, and off the `Pool`. -/
theorem Pre.wd_quiet (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) (hcp : c.CallerPool it) {q : BitVec 64} (hq : c.WD it q) :
    c.Quiet it q ∧ ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  have hreg : InRegions c.regs q ∨ q = it := by
    rcases hq with hx | hx | hx
    · exact .inl ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)⟩
    · exact .inl ⟨(reg c.m0 .r8, 32), by simp [Call.regs], Nat.lt_of_lt_of_le hx (Nat.le_of_ble_eq_true rfl)⟩
    · exact .inr (eq_one hx)
  obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc hreg
  obtain ⟨p1, -, p3⟩ := hp.priv hit hq
  have hP : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := fun hP => by
    obtain ⟨h1, -, -, -, h5⟩ := hp.pool_off hP
    rcases hq with hx | hx | hx
    · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
    · exact h5 (Nat.lt_of_lt_of_le hx (by decide))
    · rw [eq_one hx] at hP
      exact hcp.it hP
  refine ⟨⟨not_gone p1 f3 f2, fun l hl i hi hx => p3 l hl i hi (eq_one hx).symm, f2, f1,
    fun hT hx => hP (.inl (.inl ⟨hT, .inr (.inl hx)⟩)), .inl hq⟩, hP⟩

/-! ## The record -/

/-- The tiles in memory that keeps the window. -/
theorem Call.TilesAt.keep (h : c.TilesAt d) (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hs : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → d'.get? q = d.get? q) : c.TilesAt d' := by
  intro i hi j hj n hn
  have hnw := (Call.tcap_mapped (d := c.m0) hp hrl fun _ _ h => h).2.2.1
  have hn8 : n < 8 := by
    rw [TCapture.length_tileBytes] at hn
    exact hn
  exact (hs _ (Nat.lt_of_lt_of_le (TCapture.tile_out (Call.tcap_geometry hp) hnw hi (TCapture.word_tile hj hn8))
    (Call.tcap_out_le hp hrl))).trans (h i hi j hj n hn)

/-- **The record across writes on quiet bytes.** -/
theorem Call.LateC.write (h : c.LateC it σ ls d) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) (hk : Kept d d') {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ q, W q → c.Quiet it q) : c.LateC it σ ls d' where
  rt := ProverX64V3Clmul.Runtime.RtAt.of_same h.rt hk hs (fun q hq ho => (hW q hq).gone (h.own q ho))
    fun l hl i hi hq => (hW _ hq).got l hl i hi (BarFix.self _)
  scratch := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside h.scratch hk hs
    fun _ hi q hq hw => (hW q hw).scr (cell_region hi hq)
  own := h.own
  lines := h.lines
  threads := h.threads
  live := h.live
  fresh := h.fresh
  kept := fun q h1 h2 => hk q (h.kept q h1 h2)
  hole := fun p h1 h2 => by
    rw [hs p fun hw => (hW p hw).gone (.inr (.inl h2))]
    exact h.hole p h1 h2
  mem := fun q hq => (hs q fun hw => hq (hW q hw).late).trans (h.mem q hq)
  woken := fun hT => (h.woken hT).trans (Woken.of_kept fun q hq => hs q fun hw => (hW q hw).array hT hq)
  out := h.out.keep hp hrl fun q hq => hs q fun hw => (hW q hw).window hq

/-- **The record across the code's own writes.** -/
theorem Call.Late.write (h : c.Late it σ ls d) (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hk : Kept d d') (hw : SameOutside d d' (c.WD it)) : c.Late it σ ls d' :=
  ⟨h.core.write hp hrl hk hw fun _ hq => (hp.wd_quiet hit hin hs hc hcp hq).1, fun hT =>
    (h.words hT).keep fun q hq => hw q fun hx =>
      (hp.wd_quiet hit hin hs hc hcp hx).2 (.inl (.inl ⟨hT, .inl hq⟩))⟩

/-- **The pool is ready for the next dispatch.** -/
theorem Call.Late.ready (h : c.Late it σ ls d) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it) :
    PoolReady σ c.T c.pool c.wp c.cell { c.sc with lines := ls } d := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  refine PoolReady.carry hPR h.core.threads h.core.rt.2.1 h.core.rt.2.2 h.core.scratch
    (fun b hb ⟨q, hq, hm⟩ => h.core.live b hb fun i hi e => ?_)
    (fun i h0 hi => h.core.live _ ?_ fun j _ => threadBlock_ne_line _ _) h.words
    (fun q hq => h.core.mem q (hp.fixed_off hsh hin hq)) h.core.woken
  · rw [e] at hq
    exact (hp.pool_off (.inl (.inl hm))).2.2.2.1 (line_region hi hq)
  · exact ((hPR.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1

/-- **What a dispatch reads later** is off the call's stack and none of the runtime's. -/
theorem Call.Late.reads_off (h : c.Late it σ ls d) (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hs : c.PubShared it) {q : BitVec 64} (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ σ.own q := by
  have off : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → (c.m0.dmem.get? q).isSome →
      ¬ scratchRet c.m0 c.S q ∧ ¬ σ.own q := fun h1 h2 => by
    obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off h1
    exact ⟨a1, fun ho => not_gone a2 h2 a4 (h.core.own q ho)⟩
  rcases hq with (hq | hq) | ⟨i, hi, hq⟩
  · have hT := hq.1
    rcases PoolMem.back h.core.woken (fun hT q hq => h.core.mem q (hp.fixed_off hsh hin (.inr (.inr ⟨hT, hq⟩)))) hq
      with hq | ⟨i, h0, hi, hq⟩
    · exact off (.inl (.inl hq)) (hp.reads_some (.inl hq))
    · obtain ⟨-, rs, -, hSA⟩ := hp.sharedApart
      have hx : StartMem c.σ c.T c.sc.tbs q := .inl ⟨i, h0, hi, .inl hq⟩
      exact off (.inr (.inr ⟨hT, hx⟩)) ((hSA.2.2.2.2.2 hT).1 q (.inl hx))
  · exact off (.inl (.inr hq)) (hp.reads_some (.inr hq))
  · exact ⟨fun hx => hs.scr q (cell_region hi hq) hx, fun ho => ((h.core.scratch i hi).2.2.2.1 q hq).1 ho⟩

/-! ## At 425 on the inline path -/

/-- A byte of the pool or of the workers' array is the entry's at a cut before the dispatch. -/
theorem Call.MemAt.pool_same {g : Nat → BitVec 64} {e : MachineData} (h : c.MemAt Sc it g e) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) {q : BitVec 64} (hq : PoolMem c.pool c.wp c.T c.m0.dmem q) :
    e.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨h1, h2, h3⟩ := hp.reads_off hsh (.inl (.inl hq))
  exact h.far_same hp hSc h1 h2 h3 (hsh.1 q (.inl (.inl hq))) (hp.reads_some (.inl hq))

/-- The message is the entry's at a cut before the dispatch. -/
theorem Call.MemAt.tiles {g : Nat → BitVec 64} {e : MachineData} (h : c.MemAt Sc it g e) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hin : c.InlShared it)
    (ht : ∀ i < c.tcap.tiles, ∀ j < c.tcap.chunk, BytesAt d (c.tcap.outAddr i j) (c.tcap.tileBytes e.dmem i j)) :
    c.TilesAt d := by
  intro i hi j hj
  have h1 := ht i hi j hj
  obtain ⟨ev, tb, -, -, -, hI⟩ := hp.inputs hin
  rw [ProverX64V3Clmul.Ntt.Transpose.tile_same (d := c.m0.dmem) (Call.tcap_geometry hp) (fun q hq => ?_) hi hj] at h1
  · exact h1
  · obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := hI q ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩
    exact h.far_same hp hSc h1 h2 h5 h6 h7

/-- **The record after the inline call**, `s` the state at 424. -/
theorem Call.InlinedT.late {s st : MachineState} (h : c.InlinedT k S' σ s.data st) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hS : tlmStack S' + 624 ≤ c.S) {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    ∃ σ' ls, c.Late it σ' ls st.data.dmem := by
  have hD : c.MemAt Sc it g s.data := hA.p.1.mem
  have hrl := hA.p.1.plan.noLanes
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hT0 : 0 < c.T := by
    obtain ⟨_, _, -, -, -, -, hT⟩ := hp.topo
    exact hT
  obtain ⟨σ1, -, -, -, -, hh⟩ := hD.rt
  obtain ⟨e, hsp, hk1, hs1, -, -, ⟨σ', l0, r1, r2, r3, r4, r5, r6, r7⟩, -, -, t7⟩ := id h.call
  -- what the closure's step may take is what may be released
  have rtm : ∀ p, RtMem σ c.T c.sc.lines e.dmem p → c.RtGone p := fun p hx => by
    rcases hx with hx | hx | hx
    · exact (h.owns p hx).imp_right .inl
    · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hk1 p (hA.kept.getRt
        (fun ho => hn (.inl ho)) ?_)) hx
      cases hm : c.m0.dmem.get? p with
      | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
      | some v => rfl
    · exact .inr (.inr hx)
  -- the pool's bytes are the entry's
  have pool : ∀ q, PoolMem c.pool c.wp c.T c.m0.dmem q → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    obtain ⟨h1, h2, -, h4, -⟩ := hp.pool_off (.inl (.inl hq))
    refine (h.same q fun hx => ?_).trans (hD.pool_same hp hSc hsh hq)
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
    · exact (hp.window_off hin (Nat.lt_of_lt_of_le hx (Call.tcap_out_le hp hrl))).1 (.inl (.inl hq))
    · refine h1 (hp.callee_stk hS hsp (BarFix.toRet ?_)).1
      show InRange (rspOf e - BitVec.ofNat 64 (tlmStack S')) (tlmStack S') q
      rw [hsp]
      exact hx
    · rcases hx with hx | hx
      · exact h4 (cell_region hT0 hx)
      · exact h4 (line_region hT0 hx)
    · exact h2 hx
    · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl hq)) hx
  refine ⟨σ', Function.update c.sc.lines 0 l0, ⟨r1, r2, fun p hx => rtm p (r5 p hx),
    fun i hi p hx => rtm p (r3 i hi p hx), ⟨r7.1.trans h.threads.1, r7.2.trans h.threads.2⟩,
    fun b hb hne => r4 b (by rw [h.live]; exact hb) hne,
    fun b hb hnb p hx => rtm p (r6 b hb (by rw [h.live]; exact hnb) p hx),
    fun p hg hm => h.kept p hg (hA.kept.getRt (fun ho => hg (.inl ho)) hm), fun p hp0 hu => t7 p hp0 ?_, fun q hq => ?_,
    fun hT => Woken.of_kept fun q hq => pool q ⟨hT, .inr (.inl hq)⟩, hD.tiles hp hSc hin h.tiles⟩,
    fun hT => (hPR.1.2.1 hT).words.keep fun q hq => pool q ⟨hT, .inl hq⟩⟩
  · rw [hs1 p fun hx => ProverAsm.Runtime.not_none_of_some
      (hp.stk_some (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))) hu]
    exact hh p hp0 hu
  · refine (h.same q fun hx => hq ?_).trans (hD.mem q fun hx => hq ?_)
    · rcases hx with hx | hx | hx | hx | hx | hx
      · exact .inr (.inr (.inl (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))))
      · exact .inr (.inl (Nat.lt_of_lt_of_le hx (Call.tcap_out_le hp hrl)))
      · refine .inr (.inr (.inl (hp.callee_stk hS hsp (BarFix.toRet ?_)).1))
        show InRange (rspOf e - BitVec.ofNat 64 (tlmStack S')) (tlmStack S') q
        rw [hsp]
        exact hx
      · rcases hx with hx | hx
        · exact .inr (.inr (.inr (.inr (.inl (cell_region hT0 hx)))))
        · exact .inr (.inr (.inr (.inr (.inl (line_region hT0 hx)))))
      · exact .inr (.inr (.inr (.inl (.inl hx))))
      · exact .inr (.inr (.inr (.inl (.inr (.inl hx)))))
    · rcases hx with hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inr (.inr (.inl (.inl hx))))
      · exact .inr (.inr (.inl (hp.on_stack hSc (.inr hx))))
      · exact .inr (.inr (.inr (.inl (.inr (.inl hx)))))

/-! ## At 425 on the pool's path -/

/-- **The record after the pool's wait and the locks' release**, `s` the state at 305. -/
theorem Call.Transposed.late {m : MachineData} {s st : MachineState} (h : c.Transposed it k S σ s.data.dmem m st)
    (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hS : S + drainFrame + 624 ≤ c.S) {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own))
    (hrel : Released c.pool st.data.dmem d) : ∃ σ' ls, c.Late it σ' ls d := by
  obtain ⟨s0, he, hS0⟩ := id h.site
  have h' : c.Transposed it k S σ s0.dmem m st := by
    rw [he]
    exact h
  obtain ⟨_, E⟩ := id h'.entry
  obtain ⟨σ', ls, P⟩ := id h.post
  have hT := hS0.two
  have hD : c.MemAt Sc it g s.data := hA.p.1.mem
  have hrl := hA.p.1.plan.noLanes
  have PP := hS0.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := hb.2
  obtain ⟨σ1, -, -, -, -, hh⟩ := hD.rt
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := P.step
  have inP : ∀ i < 640, InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 i) := fun i hi =>
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have mapped : ∀ q, ¬ c.σ.own q → (c.m0.dmem.get? q).isSome → (m.dmem.get? q).isSome := fun q h1 h2 =>
    E.mem.kept q (by rw [he]; exact hA.kept.getRt h1 h2)
  have rtm : ∀ p, RtMem σ c.T c.sc.lines m.dmem p → c.RtGone p := fun p hx => by
    rcases hx with hx | hx | hx
    · rcases hS0.since.own p hx with (hx | hx | hx) | ⟨_, hx, -⟩
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
      · exact absurd hx List.not_mem_nil
    · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (mapped p
        (fun ho => hn (.inl ho)) ?_) hx
      cases hm : c.m0.dmem.get? p with
      | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
      | some v => rfl
    · exact .inr (.inr hx)
  -- the record at the end of the wait
  have core : c.LateC it σ' ls st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans hS0.since.threads.1, r7.2.trans hS0.since.threads.2⟩,
      fun b hb hne => r4 b (by rw [hS0.live]; exact hb) hne,
      fun b hb hnb p hx => rtm p (r6 b hb (by rw [hS0.live]; exact hnb) p hx),
      fun p hg hm => P.kept p (fun hx => hg (rtm p hx)) (mapped p (fun ho => hg (.inl ho)) hm),
      fun p hp0 hu => P.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_, hD.tiles hp hSc hin P.tiles⟩
    · rw [E.mem.same p fun hx => ?_]
      · rw [he]
        exact hh p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (tileSite_ok.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨hT, .inl hx⟩)) hu
    · have low : ∀ {o : Nat}, o + 8 ≤ 640 → InRange (c.pool + BitVec.ofNat 64 o) 8 q → c.LateW it q := fun ho hx =>
        .inr (.inr (.inr (.inr (.inr ⟨hT, .inl (BarFix.sub hx ho (by decide))⟩))))
      refine (P.same q fun hx => hq ?_).trans ((E.mem.same q fun hx => hq ?_).trans
        ((congrArg (fun d0 : DataMem => d0.get? q) he).trans (hD.mem q fun hx => hq ?_)))
      · rw [E.rdi] at hx
        rcases hx with (hx | hx | (hx | hx) | hx) | hx | ⟨i, hi, hx⟩ | hx
        · exact .inr (.inr (.inl (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1))
        · exact low (by decide) hx
        · exact low (by decide) hx
        · exact low (by decide) hx
        · refine .inr (.inr (.inr (.inr (.inr ⟨hT, .inr (hx.imp_left fun hx => ?_)⟩))))
          exact lateMem_same hS0.since.threads hx
        · exact .inr (.inr (.inr (.inl (rtm q hx))))
        · exact .inr (.inr (.inr (.inr (.inl (cell_region hi hx)))))
        · exact .inr (.inl (Nat.lt_of_lt_of_le hx (Call.tcap_out_le hp hrl)))
      · rcases hx with hx | hx
        · exact .inr (.inr (.inl (hp.fr_stk (tileSite_ok.inWr hx))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨hT, .inl hx⟩))))
      · rcases hx with hx | hx | hx | hx
        · exact .inl hx
        · exact .inr (.inr (.inr (.inl (.inl hx))))
        · exact .inr (.inr (.inl (hp.on_stack hSc (.inr hx))))
        · exact .inr (.inr (.inr (.inl (.inr (.inl hx)))))
    · have hw := h.woken
      rw [hS0.since.threads.2] at hw
      have hM : PubMem tileSite c it s0.dmem m.dmem := E.mem
      refine Woken.trans (Woken.of_kept fun q hq => ?_) hw
      refine (hM.arr hS0 tileSite_ok hp hs hq).trans ?_
      rw [he]
      exact hD.pool_same hp hSc hsh ⟨hT, .inr (.inl hq)⟩
  -- the release writes three words of the `Pool`
  have quiet : ∀ q, InRange c.pool poolBytes q → c.Quiet it q := fun q hq => by
    have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inl hq⟩
    obtain ⟨-, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
    exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun hx => (hp.window_off hin hx).1 (.inl hr), fun _ hx =>
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hb.2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq,
      .inr (.inr (.inr (.inr (.inr ⟨hT, .inl hq⟩))))⟩
  refine ⟨σ', ls, core.write hp hrl hrel.kept (W := InRange c.pool poolBytes) hrel.far quiet, fun _ => ?_⟩
  -- the `Pool`'s words
  have w0 := PP.words
  have byte : ∀ i < 640, ¬ (536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560) → 392 ≤ i ∧ (i < 512 ∨ 540 ≤ i) →
      d.get? (c.pool + BitVec.ofNat 64 i) = s0.dmem.get? (c.pool + BitVec.ofNat 64 i) := fun i hi hn h1 => by
    have hno : ∀ {x : Nat}, x + 8 ≤ 392 →
        ¬ InRange (c.pool + BitVec.ofNat 64 x) 8 (c.pool + BitVec.ofNat 64 i) := fun hx hq => by
      rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
    refine (hrel.pool i hi hn).trans ((h'.shared hS0 hp hs hin hS hrl (.inl (inP i hi))
      (hp.reads_some (.inl ⟨hT, .inl (inP i hi)⟩))
      ⟨hno (by decide), fun hx => hx.elim (hno (by decide)) (hno (by decide))⟩).trans (E.mem.pool i hi ?_))
    unfold ProverX64V3Clmul.Runtime.PubOff
    omega
  have word : ∀ {o n v : Nat}, 560 ≤ o ∧ o + n ≤ 640 → WordAt s0.dmem (c.pool + BitVec.ofNat 64 o) n v →
      WordAt d (c.pool + BitVec.ofNat 64 o) n v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact byte _ (by omega) (by omega) (by omega)
  -- a lock: its futex word is written, its poison byte is not
  have lock : ∀ {o : Nat}, o = 536 ∨ o = 544 → WordAt d (c.pool + BitVec.ofNat 64 o) 4 0 →
      WordAt s0.dmem (c.pool + BitVec.ofNat 64 o) 5 0 → WordAt d (c.pool + BitVec.ofNat 64 o) 5 0 := fun ho h1 h2 =>
    ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
      by_cases h4 : i < 4
      · exact ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h1 i h4
      · have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h2 i hi
        rw [po_off] at this ⊢
        exact (byte _ (by omega) (by omega) (by omega)).trans this
  obtain ⟨w1, w2, -, w4, w5, -⟩ := w0
  obtain ⟨j, hw, -⟩ := h.waited
  rw [E.rdi] at hw
  refine ⟨lock (.inl rfl) hrel.lock w1, lock (.inr rfl) hrel.panicLock w2, hrel.payload, word (by decide) w4,
    word (by decide) w5, _, Nat.le_add_right _ j, hw.of_agree fun i hi => ?_⟩
  rw [po_off]
  exact hrel.pool _ (by unfold poolEntry poolBytes; omega) (by unfold poolEntry; omega)

end

end

#guard_axioms Call.Late.ready
#guard_axioms Call.InlinedT.late
#guard_axioms Call.Transposed.late

end ProverX64V3Clmul.Ntt.Transform
