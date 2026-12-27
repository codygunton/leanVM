module

public import ProverX64V3Clmul.Ntt.Transpose.JobTile
public import ProverX64V3Clmul.Ntt.Transpose.JobCut
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: the boundaries at a tile, and a tile's end

- `Base`: what holds of claim `c` at tile `u` with its worker's `SCRATCH` at rest: the tiles before `u` are in the
  output, the shared bytes are the dispatch's.
- `AtHead`, `AtCut`, `Returned`: the closure at the head, at a cut of tile `u`, or after its return, by the claim's own
  bytes. `Nx` is the head at `u`, or the return after the last tile.
- `Base.stay`, `Nx.stay`, `AtCut.stay`: they stay when other workers write.
- `Here`: what `LocalJob.walk` gives of the ghost state. `head_at2`, `cut_at2`: with it, a boundary is a cut of the
  closure's call from the present memory (`jctx`).
- `tile_next`: a tile's end (`TileOut`) is the boundary at the next tile.
- `seg_end`: a segment that ends at a boundary without a call, the last one too.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- The return address of a claim entered at `m0`. -/
def r16 (m0 : MachineData) : BitVec 64 := NativeRustcX64.word m0.dmem (rspOf m0)

/-- The claim's call at tile `u`, for the facts that read neither memory nor the runtime. -/
def gx (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat) : Ctx :=
  jctx D t c m0 D.σ (0#64, 0) u m0.dmem

/-- **The bytes that a boundary's cut speaks of**: the closure's frame with its return address, the worker's cell, the
shared bytes. -/
def Own [Kraken.Labels] (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (∃ i < 184, q = rspOf m0 - 176#64 + BitVec.ofNat 64 i) ∨
    InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q ∨ Shared t D.job.data q

/-- **Claim `c` at tile `u`**, entered at `m0`, with the blocks `tk` in its worker's hands and the scratch at rest. -/
structure Base [Kraken.Labels] (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  mem : ∀ q, Shared t D.job.data q → st.data.dmem.get? q = D.mem.get? q
  lo : c.start ≤ u
  done : ∀ i, c.start ≤ i → i < u → ∀ j < t.chunk, BytesAt st.data.dmem (t.outAddr i j) (t.tileBytes D.mem i j)
  df : st.data.df = false
  line : ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

/-- **At the task loop's head**, tile `u`. -/
def AtHead [Host] (k : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat) (st : MachineState) :
    Prop :=
  ∃ g, Anch k m0 (r16 m0) head g st ∧ HG (gx D t c m0 u) g

/-- **At the cut `C`** of tile `u`, with the captured values. -/
def AtCut [Host] (k : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (C : Cut2) (u : Nat)
    (st : MachineState) : Prop :=
  ∃ g, Anch k m0 (r16 m0) C g st ∧ HG (gx D t c m0 u) g ∧ VG (gx D t c m0 u) g

/-- **After the claim's return.** -/
def Returned (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g

/-- **The boundary at tile `u`**: the head, or the return after the last tile. -/
def Nx [Host] (k : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Base D t c m0 u tk st ∧ ((u < c.stop ∧ AtHead k D t c m0 u st) ∨ (u = c.stop ∧ Returned m0 st))

/-- **What `LocalJob.walk` says of the ghost state** at the start of a segment of claim `c`. -/
structure Here [Kraken.Labels] (D : Disp) (c : Claim) (γ : Ghost) (d : DataMem) : Prop where
  claim : ClaimOf D.T D.job.tasks c
  ghost : GhostOk D.rt D.T γ d
  solid : Solid D γ d
  hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q
  fresh : ∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q

end

public section

/-! ## The tiles' bytes -/

/-- **A tile's bytes come from the message only.** -/
theorem tile_same {t : TCapture} (hg : t.Geometry) {d d' : DataMem}
    (he : ∀ q, InRange t.msg (8 * t.msgLen) q → d'.get? q = d.get? q) {i j : Nat} (hi : i < t.tiles)
    (hj : j < t.chunk) : t.tileBytes d' i j = t.tileBytes d i j := by
  obtain ⟨-, htr, -, hc, -, hm⟩ := hg
  have hr : (i + 1) * t.tileRows ≤ t.rows := (Nat.le_div_iff_mul_le htr).mp hi
  unfold TCapture.tileBytes TCapture.srcIdx
  dsimp only
  by_cases hp : j % t.rowWords < t.pad
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    have hrw : 0 < t.rowWords := by
      rcases Nat.eq_zero_or_pos t.rowWords with h | h
      · rw [hc, h] at hj
        omega
      · exact h
    have hrow : j / t.rowWords < t.tileRows := by
      rw [hc] at hj
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
    have hlane : j % t.rowWords < t.rowWords := Nat.mod_lt _ hrw
    have hlt : (t.rowWords - 1 - j % t.rowWords) * t.rows + i * t.tileRows + j / t.rowWords < t.msgLen := by
      have h1 : (t.rowWords - 1 - j % t.rowWords + 1) * t.rows ≤ (t.rowWords - t.pad) * t.rows :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1 hr
      rw [hm]
      generalize (t.rowWords - 1 - j % t.rowWords) * t.rows = A at *
      generalize (t.rowWords - t.pad) * t.rows = B at *
      generalize i * t.tileRows = C at *
      omega
    unfold NativeRustcX64.bytesOf
    refine List.map_congr_left fun b hb => ?_
    have hb8 : b < 8 := List.mem_range.mp hb
    rw [he _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_self (by omega))]

/-! ## The regions' bytes -/

/-- The closure's frame, with its return address, is on the claim's stack. -/
theorem frame_stk {m0 : MachineData} {N : Nat} (h0 : StackOk m0 N) (hN : 176 ≤ N) {i : Nat} (hi : i < 184) :
    scratchRet m0 N (rspOf m0 - 176#64 + BitVec.ofNat 64 i) :=
  scratchRet_down (m := m0) (S := 176) (j := 0) h0 (BitVec.sub_zero _).symm hN
    (show InRange (rspOf m0 - BitVec.ofNat 64 176) (176 + 8) _ from inRange_self hi)

section
variable [Host] {k : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {u : Nat} {r0 : BitVec 64}
  {C : Cut2} {g : Nat → BitVec 64} {st : MachineState}

/-- **A property of the regions' bytes**, at a cut whose regions are the first `j` of `.L…_13`'s, from the frame, the
bytes that the closure reads, the cell, and the two GOT slots. -/
theorem Anch.all (h : Anch k m0 r0 C g st) (hl : C.labels = labs) {j : Nat} (hc : C.rs = rsV.take j) (h4 : 4 ≤ j)
    (hG : 4 < j → HG (gx D t c m0 u) g) (hV : 9 < j → VG (gx D t c m0 u) g) {R : BitVec 64 → Prop}
    (hfr : ∀ i < 184, R (rspOf m0 - 176#64 + BitVec.ofNat 64 i))
    (hro : ∀ q ∈ roRegions (gx D t c m0 u), ∀ i < q.2, R (q.1 + BitVec.ofNat 64 i))
    (hg1 : ∀ i < 8, R (gotAddr "memcpy" + BitVec.ofNat 64 i))
    (hg2 : ∀ i < 8, R (gotAddr "memset" + BitVec.ofNat 64 i)) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (C.regions g)[r]? = some (b, n))
    (hcell : r = 8 → ∀ i < 40, R (scratchCell (D.tbs c.worker) D.off + BitVec.ofNat 64 i)) :
    ∀ i < n, R (b + BitVec.ofNat 64 i) := by
  have hrs : ∀ i, i < j → C.rs[i]? = rsV[i]? := fun i hi => by
    rw [hc]
    exact List.getElem?_take_of_lt hi
  have hlen : C.rs.length = min j 14 := by
    rw [hc, List.length_take]
    rfl
  have hlt : r < C.rs.length := regions_lt hb
  have hrj : r < j := by omega
  have hr14 : r < 14 := by omega
  obtain ⟨e18, e19⟩ := h.got hl ((hrs 2 (by omega)).trans rfl) ((hrs 3 (by omega)).trans rfl)
  have e17 : g 17 = rspOf m0 - 176#64 := by
    rw [← h.base]
    exact (BitVec.add_sub_cancel _ _).symm
  have e5 : g 5 = (gx D t c m0 u).a := h.regs .rdi
  rw [Cut.regions_get, hrs r hrj] at hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb; rw [e17]; exact hfr
  · obtain ⟨rfl, rfl⟩ := hb; rw [e5]
    exact hro ((gx D t c m0 u).a, 8) (by simp [roRegions, bodyRegions, TCapture.reads])
  · obtain ⟨rfl, rfl⟩ := hb; rw [e18]; exact hg1
  · obtain ⟨rfl, rfl⟩ := hb; rw [e19]; exact hg2
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hG (by omega)).1]; exact hro _ cl_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hG (by omega)).2.1]; exact hro _ fp_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hG (by omega)).2.2.1]; exact hro _ view_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hG (by omega)).2.2.2.1]; exact hro _ cap_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hG (by omega)).2.2.2.2.1]; exact hcell rfl
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hV (by omega)).1]; exact hro _ tr_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hV (by omega)).2.1]; exact hro _ rw_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hV (by omega)).2.2.1]; exact hro _ pad_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hV (by omega)).2.2.2.1]; exact hro _ rows_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [(hV (by omega)).2.2.2.2.1]; exact hro _ st_mem
  · omega

/-- The regions' bytes are the ones that the boundary speaks of. -/
theorem Anch.own (h : Anch k m0 r0 C g st)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0) (hl : C.labels = labs)
    {j : Nat} (hc : C.rs = rsV.take j) (h4 : 4 ≤ j) (hG : 4 < j → HG (gx D t c m0 u) g)
    (hV : 9 < j → VG (gx D t c m0 u) g) (r : Nat) (b : BitVec 64) (n : Nat)
    (hb : (C.regions g)[r]? = some (b, n)) : ∀ i < n, Own D t c m0 (b + BitVec.ofNat 64 i) := by
  refine h.all hl hc h4 hG hV (fun i hi => .inl ⟨i, hi, rfl⟩) (fun q hq i hi => ?_)
    (fun i hi => .inr (.inr (.inr ⟨"memcpy", by simp [slotSyms], inRange_self hi⟩)))
    (fun i hi => .inr (.inr (.inr ⟨"memset", by simp [slotSyms], inRange_self hi⟩))) r b n hb
    fun _ i hi => .inr (.inl (inRange_self (n := scratchCellBytes) hi))
  exact .inr (.inr (ro_shared (σ := D.σ) (line := (0#64, 0)) (u := u) (d := m0.dmem) hp.1
    ⟨q, hq, inRange_self hi⟩))

/-- **A cut stays** when other workers write: the bytes that it speaks of are as they were. -/
theorem Anch.stay (h : Anch k m0 r0 C g st) (hC : movable C = true)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0) (hl : C.labels = labs)
    {j : Nat} (hc : C.rs = rsV.take j) (h4 : 4 ≤ j) (hG : 4 < j → HG (gx D t c m0 u) g)
    (hV : 9 < j → VG (gx D t c m0 u) g) {M : DataMem}
    (hag : ∀ q, Own D t c m0 q → M.get? q = st.data.dmem.get? q) :
    Anch k m0 r0 C g ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have ho := h.own hp hl hc h4 hG hV
  refine h.move hC (fun _ _ => rfl) (fun r b n hb i hi => ?_) fun r b n hb _ i hi => hag _ (ho r b n hb i hi)
  show (M.get? _).isSome
  rw [hag _ (ho r b n hb i hi)]
  exact h.wf.mapped r b n hb i hi

/-- **A boundary's cut is a cut of the closure's call** from the memory `d0`: the present memory, or one that differs
from it in bytes that the cut lets change. -/
theorem Anch.cut (h : Anch k m0 r0 C g st) (hC : movable C = true) {x : Ctx} {σ : RtState} {line : BitVec 64 × Nat}
    {d0 : DataMem} (hxe : x = jctx D t c m0 σ line u d0) (hx : Ok x) (hl : C.labels = labs) {j : Nat}
    (hc : C.rs = rsV.take j) (h4 : 4 ≤ j) (hG : 4 < j → HG (gx D t c m0 u) g) (hV : 9 < j → VG (gx D t c m0 u) g)
    (hk : Kept d0 st.data.dmem) {X : BitVec 64 → Prop} (hs : SameOutside d0 st.data.dmem X)
    (hw : NativeRustcX64.word d0 (rspOf m0) = r0) (hX : ∀ a, X a → InLim (C.envAt k g st.data) C.dirty a)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st.data) :
    At2 k x.m0 176 x.Out H C P g st (rtRel x.Rel) := by
  subst hxe
  have h0 := hx.tlsT
  have hts := hx.tls 0 h0
  refine h.at2 hC hk hs hw hX (fun r b n hb => ?_) hP
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ i < 8,
      ¬ (jctx D t c m0 σ line u d0).Out (gotAddr l + BitVec.ofNat 64 i) := fun hl i hi => by
    rintro (ho | ho | ho)
    · exact hx.gotOffStack hl hi (outLow ho)
    · exact (hx.got.1 _ hl).2.2 i hi ho
    · exact (hx.linesOff _ (.inr ho)).2 _ hl i hi (ProverAsm.Witness.X64.Tramp.Run.inRange_one.mpr rfl)
  refine h.all hl hc h4 hG hV (R := fun q => ¬ (jctx D t c m0 σ line u d0).Out q) (fun i hi => ?_)
    (fun q hq i hi => ?_) (got memcpy_mem) (got memset_mem) r b n hb fun _ i hi => ?_
  · have hf := hx.frameByte hi
    rintro (ho | ho | ho)
    · exact hf.2.2 ho
    · exact hx.stackNotOwn hf.2.1 ho
    · exact (hx.linesOff _ (.inr ho)).1 hf.2.1
  · have hr := hx.regions q (List.mem_of_mem_tail hq) _ (inRange_self hi)
    exact not_out hr.1 hr.2.1 (hr.2.2.2 0 h0)
  · have hin : InRange (jctx D t c m0 σ line u d0).cell scratchCellBytes
        ((jctx D t c m0 σ line u d0).cell + BitVec.ofNat 64 i) := inRange_self (n := scratchCellBytes) hi
    rintro (ho | ho | ho)
    · exact hx.scratchOff 0 h0 _ (.inl hin) (outLow ho)
    · exact (hts.2.2.2.1 _ hin).1 ho
    · exact (hts.2.2.2.1 _ hin).2 ho

/-! ## The boundaries stay -/

/-- What `LocalJob.stable` gives, for the bytes that a boundary speaks of. -/
theorem own_agree (h : Site D t) (h0 : StackOk m0 D.S) (hs : rspOf m0 = D.stk c.worker)
    (hco : ClaimOf D.T D.job.tasks c)
    {tk : List (BitVec 64 × Nat)} {M d : DataMem}
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = d.get? q) (q : BitVec 64) (hq : Own D t c m0 q) : M.get? q = d.get? q := by
  have hN := h.room
  rcases hq with ⟨i, hi, rfl⟩ | hq | hq
  · exact hag _ (.inl (LocalJob.scratch_local hs hco (frame_stk h0 (by omega) hi)))
  · exact hag q (.inr (.inr (.inr (.inl hq))))
  · exact hag q (.inr (.inl hq))

theorem Base.stay {tk : List (BitVec 64 × Nat)} (b : Base D t c m0 u tk st) (hu : u ≤ c.stop) {M : DataMem}
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = st.data.dmem.get? q) : Base D t c m0 u tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨line, hl, ht⟩ := b.line
  refine ⟨b.pre, b.stk, fun q hq => (hag q (.inr (.inl hq))).trans (b.mem q hq), b.lo,
    fun i h1 h2 j hj n hn => ?_, b.df, line,
    LocalJob.scratchAt_congr hl (fun q hq => hag q (.inr (.inr (.inr (.inl hq))))) ?_, ht⟩
  · have hn8 : n < 8 := by rwa [TCapture.length_tileBytes] at hn
    exact (hag _ (.inr (.inr (.inl ⟨i, h1, Nat.lt_of_lt_of_le h2 hu, TCapture.word_tile hj hn8⟩)))).trans
      (b.done i h1 h2 j hj n hn)
  · exact LocalJob.mapped_line (γ := ⟨D.σ, fun _ => tk, fun _ => False⟩) (w := 0) ht hm

/-- `Base` in a state with the shared bytes and the claim's tiles as they were, and a scratch at rest. -/
theorem Base.of_same {tk tk' : List (BitVec 64 × Nat)} (b : Base D t c m0 u tk st) (hu : u ≤ c.stop)
    {st' : MachineState} (hsh : ∀ q, Shared t D.job.data q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hw : ∀ q, t.ClaimW c q → st'.data.dmem.get? q = st.data.dmem.get? q) (hdf : st'.data.df = false)
    (hl : ∃ line, ScratchAt st'.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk' = lineTok line) :
    Base D t c m0 u tk' st' :=
  ⟨b.pre, b.stk, fun q hq => (hsh q hq).trans (b.mem q hq), b.lo, fun i h1 h2 j hj n hn => by
    have hn8 : n < 8 := by rwa [TCapture.length_tileBytes] at hn
    exact (hw _ ⟨i, h1, Nat.lt_of_lt_of_le h2 hu, TCapture.word_tile hj hn8⟩).trans (b.done i h1 h2 j hj n hn),
    hdf, hl⟩

theorem AtCut.stay (h : AtCut k D t c m0 C u st) (hC : movable C = true)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0) (hl : C.labels = labs)
    {j : Nat} (hc : C.rs = rsV.take j) (h4 : 4 ≤ j) {M : DataMem}
    (hag : ∀ q, Own D t c m0 q → M.get? q = st.data.dmem.get? q) :
    AtCut k D t c m0 C u ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨g, ha, hG, hV⟩ := h
  exact ⟨g, ha.stay hC hp hl hc h4 (fun _ => hG) (fun _ => hV) hag, hG, hV⟩

theorem AtHead.stay (h : AtHead k D t c m0 u st)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0) {M : DataMem}
    (hag : ∀ q, Own D t c m0 q → M.get? q = st.data.dmem.get? q) :
    AtHead k D t c m0 u ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨g, ha, hG⟩ := h
  exact ⟨g, ha.stay movable_head hp rfl (j := 9) rfl (by decide) (fun _ => hG)
    (fun h9 => absurd h9 (Nat.lt_irrefl 9)) hag, hG⟩

theorem Nx.stay {tk : List (BitVec 64 × Nat)} (h : Nx k D t c m0 u tk st) (hs : Site D t)
    (hco : ClaimOf D.T D.job.tasks c) {M : DataMem} (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = st.data.dmem.get? q) : Nx k D t c m0 u tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨b, h⟩ := h
  have hu : u ≤ c.stop := h.elim (fun h => Nat.le_of_lt h.1) fun h => Nat.le_of_eq h.1
  exact ⟨b.stay hu hm hag, h.imp (fun h => ⟨h.1,
    h.2.stay b.pre (own_agree hs b.pre.2.2.2.1 b.stk hco hag)⟩) fun h => ⟨h.1, h.2⟩⟩

end

/-! ## A boundary as a cut of the claim's call -/

section
variable [Host] {k : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **The claim's call exists** at a boundary with the scratch at rest. -/
theorem Base.rest (b : Base D t c m0 u (γ.tok c.worker) st) (w : Here D c γ st.data.dmem) :
    ∃ line, Rest D t c m0 γ line st.data.dmem := by
  obtain ⟨line, hl, ht⟩ := b.line
  exact ⟨line, w.claim, b.pre, b.stk, w.ghost, w.solid, w.hands, w.fresh, b.mem, hl, ht⟩

/-- The runtime at the start of the call. -/
theorem kept0 {x : Ctx} (hx : Ok x) : RtKept x x.m0.dmem := by
  obtain ⟨-, h2, h3, -, h5, -⟩ := hx.rtPre
  exact ⟨x.σ0, ⟨h2, h3, h5⟩, rfl, fun _ h => .inl h, ⟨rfl, rfl⟩, fun _ _ h => h⟩

/-- **The head's facts** at the start of the call. -/
theorem Base.ph (b : Base D t c m0 u (γ.tok c.worker) st) (h : Site D t) (r : Rest D t c m0 γ line st.data.dmem)
    (hu : u < c.stop) (hG : HG (gx D t c m0 u) g) : Ph (jctx D t c m0 γ.rt line u st.data.dmem) g st.data := by
  have hx := jctx_ok h r u
  have e30 : (g 30).toNat = u := hG.2.2.2.2.2.2
  have esi : (reg m0 .rsi).toNat = c.start := r.pre.2.1
  have edx : (reg m0 .rdx).toNat = c.stop := r.pre.2.2.1
  refine ⟨hG, ?_, ?_, ?_, fun _ _ _ _ _ => rfl, hx.rtNow (kept0 hx) (Kept.toRel fun _ h => h)
    (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim), b.df⟩
  · show (reg m0 .rsi).toNat ≤ (g 30).toNat
    rw [esi, e30]
    exact b.lo
  · show (g 30).toNat < (reg m0 .rdx).toNat
    rw [edx, e30]
    exact hu
  · intro i h1 h2 j hj
    have h1 : c.start ≤ i := by rw [← esi]; exact h1
    have h2 : i < u := by rw [← e30]; exact h2
    have hj : j < t.chunk := hj
    show BytesAt st.data.dmem (t.outAddr i j) (t.tileBytes st.data.dmem i j)
    rw [tile_same (d := D.mem) h.geom (fun q hq => r.mem q (.inl ⟨_, List.mem_cons_self, hq⟩))
      (Nat.lt_of_lt_of_le (Nat.lt_trans h2 hu) (Nat.le_trans r.claim.2.1 h.tasks)) hj]
    exact b.done i h1 h2 j hj

/-- **The head at a boundary is the head of the claim's call.** -/
theorem head_at2 (b : Base D t c m0 u (γ.tok c.worker) st) (h : Site D t) (r : Rest D t c m0 γ line st.data.dmem)
    (hu : u < c.stop) (ha : Anch k m0 (r16 m0) head g st) (hG : HG (gx D t c m0 u) g) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem) :
    At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st (rtRel x.Rel) := by
  subst hxe
  exact ha.cut movable_head rfl (jctx_ok h r u) rfl (j := 9) rfl (by decide) (fun _ => hG)
    (fun h9 => absurd h9 (Nat.lt_irrefl 9)) (fun _ h => h) (X := fun _ => False) (fun _ _ => rfl)
    (ha.word movable_head) (fun _ h => h.elim) (b.ph h r hu hG)

/-- **The cut of a tile's start, or of `register`'s return**, at a boundary. -/
theorem cut_at2 (b : Base D t c m0 u (γ.tok c.worker) st) (h : Site D t) (r : Rest D t c m0 γ line st.data.dmem)
    (hu : u < c.stop) {C : Cut2} (hC : movable C = true) (hl : C.labels = labs) {j : Nat} (hc : C.rs = rsV.take j)
    (h4 : 4 ≤ j) (ha : Anch k m0 (r16 m0) C g st) (hG : HG (gx D t c m0 u) g) (hV : VG (gx D t c m0 u) g) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem) :
    At2 k x.m0 176 x.Out (Hh x) C (PT x) g st (rtRel x.Rel) := by
  subst hxe
  exact ha.cut hC rfl (jctx_ok h r u) hl hc h4 (fun _ => hG) (fun _ => hV) (fun _ h => h) (X := fun _ => False)
    (fun _ _ => rfl) (ha.word hC) (fun _ h => h.elim) ⟨b.ph h r hu hG, hV⟩

/-! ## A tile's end -/

/-- **A shared byte is none of the claim's footprint.** -/
theorem Rest.shared_off {d : DataMem} (r : Rest D t c m0 γ line d) (h : Site D t) {q : BitVec 64}
    (hq : Shared t D.job.data q) : ¬ jWr D True t.ClaimW c m0 γ q := by
  obtain ⟨b1, -, b3, -, b5⟩ := h.bytes q (.inl hq)
  intro hw
  rcases LocalJob.jWr_cases hw with hw | hw | ⟨-, hw⟩ | hw
  · rcases hq with hq | ⟨l, hl, hq⟩
    · exact TCapture.claim_reads (T := D.T) h.geom h.nw h.apart
        ⟨r.claim.1, Nat.le_trans r.claim.2.1 h.tasks, r.claim.2.2⟩ hw hq
    · refine h.off q (.inr (h.out r.claim hw)) l ((show ∀ l ∈ slotSyms, l ∈ runtimeSyms by decide) l hl)
        (q - gotAddr l).toNat hq ?_
      rw [BarFix.at_off]
      exact BarFix.self q
  · exact b1 (LocalJob.scratch_local r.stk r.claim hw)
  · exact b5 _ r.claim.2.2 hw
  · exact b3 (r.hands q hw)

/-- **A run of the claim's call keeps the mapped bytes mapped**, if its cuts keep all but the scratch's old lines, and
these are the lines in the worker's hands at its end. -/
theorem Rest.kept {d d' : DataMem} (r : Rest D t c m0 γ line d) (h : Site D t) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt line u d) (hk : KeptRel (rtRel x.Rel) d d')
    (hs : SameOutside d d' (jWr D True t.ClaimW c m0 γ)) (hl : ∀ b ∈ γ.tok c.worker, Mapped d' b.1 b.2) :
    Kept d d' := by
  subst hxe
  intro p hp
  by_cases hr : (jctx D t c m0 γ.rt line u d).Rel p
  · rcases hr with ho | hn
    · rw [hs p fun hw => (r.foot h hw).2.2.1 ho]
      exact hp
    · obtain ⟨b, hb, hq⟩ := r.hand hn
      exact LocalJob.mapped_at (hl b hb) hq
  · exact hk.getRt hr hp

omit [Host] in
/-- The lines of a scratch at rest, or borrowed, are data memory. -/
theorem tok_mapped {d : DataMem} {cell : BitVec 64} {l : BitVec 64 × Nat} {f len : Nat} (hF : ScratchF d cell l f len)
    {tk : List (BitVec 64 × Nat)} (ht : tk = lineTok l) : ∀ b ∈ tk, Mapped d b.1 b.2 := fun b hb => by
  rw [ht] at hb
  obtain ⟨rfl, -⟩ := mem_lineTok.1 hb
  exact hF.2.2.2.2.2.2.2.1

/-- **A tile's end is the boundary at the next tile.** -/
theorem tile_next (b : Base D t c m0 u (γ.tok c.worker) st) (h : Site D t)
    (r : Rest D t c m0 γ line st.data.dmem) (hu : u < c.stop)
    (hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0) {st' : MachineState}
    (ho : TileOut k (jctx D t c m0 γ.rt line u st.data.dmem) st')
    (hs : SameOutside st.data.dmem st'.data.dmem (jWr D True t.ClaimW c m0 γ)) :
    Nx k D t c m0 (u + 1) (γ.tok c.worker) st' ∧ Kept st.data.dmem st'.data.dmem := by
  obtain ⟨ho, l, len, hpos, hIn⟩ := ho
  have htok : γ.tok c.worker = lineTok l := line_pin r hIn hpos
  obtain ⟨_, _, hF, _⟩ := id hIn
  have esi : (reg m0 .rsi).toNat = c.start := r.pre.2.1
  have edx : (reg m0 .rdx).toNat = c.stop := r.pre.2.2.1
  have hmem : ∀ q, Shared t D.job.data q → st'.data.dmem.get? q = D.mem.get? q := fun q hq =>
    (hs q (r.shared_off h hq)).trans (r.mem q hq)
  have hline : ∃ line, ScratchAt st'.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧
      γ.tok c.worker = lineTok line := ⟨l, hF.scratchAt, htok⟩
  have hsm : ∀ {i j : Nat}, i < u + 1 → j < t.chunk → t.tileBytes st.data.dmem i j = t.tileBytes D.mem i j :=
    fun hi hj => tile_same h.geom (fun q hq => r.mem q (.inl ⟨_, List.mem_cons_self, hq⟩))
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hu) (Nat.le_trans r.claim.2.1 h.tasks)) hj
  rcases ho with ⟨h1, h2, ⟨hd, -, -, hsv, hdf, -⟩, he⟩ | ⟨g, hA⟩
  · have he : u + 1 = c.stop := he.trans edx
    refine ⟨⟨⟨b.pre, b.stk, hmem, Nat.le_succ_of_le b.lo, fun i i1 i2 j hj => ?_, hdf.trans r.pre.2.2.2.2.2.2.2.2.2,
      hline⟩, .inr ⟨he, h1.trans (congrArg Int64.ofBitVec hw), h2, hsv.1⟩⟩, ?_⟩
    · rw [← hsm i2 hj]
      exact hd i (by show (reg m0 .rsi).toNat ≤ i; rw [esi]; exact i1)
        (by show i < (reg m0 .rdx).toNat; rw [edx, ← he]; exact i2) j hj
    · intro p hp
      by_cases hrt : RtMem (jctx D t c m0 γ.rt line u st.data.dmem).σ0 1 (fun _ => line) st.data.dmem p
      · rcases hrt with ho | hn | ⟨_, _, hn⟩
        · rw [hs p fun hw => (r.foot h hw).2.2.1 ho]
          exact hp
        · exact absurd hp (not_isSome hn)
        · obtain ⟨b, hb, hq⟩ := r.hand hn
          exact LocalJob.mapped_at (tok_mapped hF htok b hb) hq
      · exact hsv.2 p hrt hp
  · obtain ⟨hG, -, hhi, hd, -, -, hdf⟩ := hA.p
    have e30 : (g 30).toNat = u + 1 := hG.2.2.2.2.2.2
    have hhi : (g 30).toNat < (reg m0 .rdx).toNat := hhi
    rw [e30, edx] at hhi
    refine ⟨⟨⟨b.pre, b.stk, hmem, Nat.le_succ_of_le b.lo, fun i i1 i2 j hj => ?_, hdf, hline⟩,
      .inl ⟨hhi, g, Anch.of (d0 := st.data.dmem) hA hw, hG⟩⟩, r.kept (u := u) h rfl hA.kept hs (tok_mapped hF htok)⟩
    rw [← hsm i2 hj]
    exact hd i (by show (reg m0 .rsi).toNat ≤ i; rw [esi]; exact i1) (by rw [e30]; exact i2) j hj

/-! ## The end of a segment without a call -/

/-- Each byte of the footprint, at the start of a segment. -/
theorem Here.foot {d : DataMem} (w : Here D c γ d) (h : Site D t) (hstk : rspOf m0 = D.stk c.worker) {q : BitVec 64}
    (hq : jWr D True t.ClaimW c m0 γ q) : ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts h.ok (h.foot w.claim w.hands) w.claim hstk w.ghost w.solid hq

/-- **A segment that ends at a boundary without a call**: the claim's code wrote its footprint only, and the live blocks
and the runtime's state are as they were. After the last segment the claim's fact holds. -/
theorem seg_end {A : Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (h : Site D t)
    (w : Here D c γ st.data.dmem) (hstk : rspOf m0 = D.stk c.worker) (hA : ¬ A) {st1 : MachineState}
    (hk : Kept st.data.dmem st1.data.dmem)
    (hs : SameOutside st.data.dmem st1.data.dmem (jWr D True t.ClaimW c m0 γ))
    (hB : B c m0 (i + 1) (γ.tok c.worker) st1) (hQ : i + 1 = n c → Q c [] st1.data.dmem) :
    SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) st1 := by
  have hf := fun q (hq : jWr D True t.ClaimW c m0 γ q) => w.foot h hstk hq
  have hg : GhostOk D.rt D.T γ st1.data.dmem :=
    LocalJob.ghostOk_congr w.ghost (fun q hq => hs q fun h => (hf q h).2.2.1 hq) hk
      fun l hl i hi => hs _ fun h => (hf _ h).2.2.2 l hl i hi (BarFix.self _)
  have hc : RtCuts.CutOk D.rt D.T c.worker γ γ st.data.dmem st1.data.dmem
      (fun q => jWr D True t.ClaimW c m0 γ q ∧ ¬ D.Id q) fun _ => False :=
    ⟨hg, ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
        fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩,
      fun _ hq => hq.elim, fun _ hq => .inl hq, fun _ hb hb' => hb'.resolve_left fun h => h hb,
      fun q hq => hs q fun h => hq (.inl ⟨h, (hf q h).1⟩)⟩
  have hp : SegPost D True A t.ClaimW Q (fun _ => i + 2) B c m0 i γ st (fun _ => False) st1 :=
    hc.segPost (fun _ hq => hq) hB (fun hn => absurd trivial hn) (fun ha => absurd ha hA) (fun p _ hn => by
      rw [hs p fun hq => not_isSome hn (hf p hq).2.1]
      exact hn) (by show i + 1 ≠ i + 2; omega)
  obtain ⟨γ', bs, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := hp
  have hbs : bs = [] := by
    rw [ite_eq_right (show ¬ i + 1 = i + 2 by omega)] at p12
    exact p12
  subst hbs
  refine ⟨γ', [], p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, ?_⟩
  split
  · exact hQ ‹_›
  · rfl

end

end

#guard_axioms Nx.stay
#guard_axioms head_at2
#guard_axioms cut_at2
#guard_axioms tile_next
#guard_axioms seg_end

end ProverX64V3Clmul.Ntt.Transpose
