module

public import ProverX64V3Clmul.Ntt.Transpose.Claims
public import ProverX64V3Clmul.Ntt.Transpose.LaneIn
public import ProverX64V3Clmul.Ntt.Transpose.CopyConf
public import ProverX64V3Clmul.Ntt.Transpose.Grow
public import ProverX64V3Clmul.Runtime.SegAlloc
public import ProverAsm.Runtime.X64.ClaimConf
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: a claim as a call of the closure, from any of its boundaries

The closure's steps (`tile_step` and its parts) speak of a call `x : Ctx` that satisfies `Ok x`. `Ok x` is on the state
at the call's entry. A claim of a dispatch runs in segments, and between two of them other workers write. So a segment
cannot use the facts of the run before it. Here is the way around: at each boundary the claim is a new call.

- `Site`: what the job needs of its dispatch. Its field `tls` is the index clause: the `tls_index` of `SCRATCH` and its
  `@DTPOFF` in the dispatch's memory. It is a premise of the job. `stop`: the dispatch stops at `handle_error`, where
  the growth of a worker's lines goes when the allocator gives no block.
- `jctx`: the call whose entry memory is the memory `d` at the boundary, with the registers that the claim was entered
  with, one worker (the claim's), and the line in that worker's `SCRATCH`.
- `pin`: the runtime of that call. It has one state only, the ghost state's. The segments between two calls of the C
  library do not change the runtime, so each state that the closure's steps give is that one.
- `jctx_ok`: this call satisfies `Ok`, from what `LocalJob.walk` gives.
- `line_eq`, `line_pin`: the line that a step gives is the one in the worker's hands.
- `body_in`, `line_in`, `lane_in`, `copy_in`: the closure's bytes are the claim's footprint (`jRd`, `jWr`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- The functions that the claims call through their GOT slots. -/
def slotSyms : List Label := ["memcpy", "memset", "posix_memalign", "free", "__cxa_thread_atexit_impl"]

/-- **What every claim reads and none writes**: `TCapture.ClaimR`, and the GOT slots. -/
def Shared [Kraken.Labels] (t : TCapture) (a q : BitVec 64) : Prop :=
  t.ClaimR a q ∨ ∃ l ∈ slotSyms, InRange (gotAddr l) 8 q

/-- The lines that a tile needs. -/
def TCapture.need (t : TCapture) : Nat := (t.chunk + 7) / 8

/-- **What the job of the captures `t` needs of its dispatch `D`.** -/
structure Site [Kraken.Labels] (D : Disp) (t : TCapture) : Prop where
  ok : LocalJob.EntryOk D
  entry : D.job.entry = Kraken.label! tlmLabel
  tasks : D.job.tasks ≤ t.tiles
  cap : TCaptureAt D.mem D.job.data t
  geom : t.Geometry
  nw : ∀ r ∈ tlmRegions t D.job.data, NoWrap r.1 r.2
  apart : ∀ r ∈ (tlmRegions t D.job.data).tail, Apart t.out (8 * t.outLen) r.1 r.2
  align : t.out.toNat % 8 = 0
  bytes : ∀ q, Shared t D.job.data q ∨ InRange t.out (8 * t.outLen) q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fixed : ∀ q, InRange t.out (8 * t.outLen) q → ¬ D.Fixed q
  off : ∀ q, t.ClaimR D.job.data q ∨ InRange t.out (8 * t.outLen) q → GotApart q 1
  tls : TlsAt D.mem D.off
  cells : CellsGot D.T D.tbs D.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  room : D.rt.budget + 304 ≤ D.S
  /-- The stop at `handle_error` of a tile that needs too many lines. For a tile of fewer there is no such stop. -/
  stop : 2 ^ 55 ≤ t.need → ∀ st : MachineState,
    st.pc = Kraken.label! ProverAsm.Runtime.X64.Reserve.handleErrorSym → D.stop st

/-- The runtime's state with the claim's thread as the only one. -/
def pinSt (σ : RtState) (tb : BitVec 64) : RtState := { σ with tls := fun i => if i = 0 then tb else 0 }

/-- **The runtime with one state**, `σ`'s. -/
def pin (rt : Runtime) (σ : RtState) (tb : BitVec 64) : Runtime where
  budget := rt.budget
  current := rt.current
  pre _ := True
  Inv σ' d := σ' = pinSt σ tb ∧ rt.Inv σ d
  inv_frame σ' d d' h hf := ⟨h.1, rt.inv_frame σ d d' h.2 fun p hp => hf p (by rw [h.1]; exact hp)⟩
  inv_rec σ' d h i hi ht := absurd (by rw [h.1]; exact ite_eq_right (Nat.ne_of_gt hi)) ht
  inv_tls σ₁ σ₂ d h₁ h₂ i _ _ := by rw [h₁.1, h₂.1]; exact ⟨rfl, rfl⟩

/-- **Claim `c`, entered at `m0`, as a call of the closure** from the memory `d`, with the runtime at `σ`, the line
`line` in its worker's `SCRATCH`, at the tile `u`. -/
def jctx (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (σ : RtState) (line : BitVec 64 × Nat) (u : Nat)
    (d : DataMem) : Ctx where
  m0 := { m0 with dmem := d }
  rt := pin D.rt σ (D.tbs c.worker)
  S := D.S - 232
  σ0 := pinSt σ (D.tbs c.worker)
  T := 1
  tbs _ := D.tbs c.worker
  off := D.off
  lines _ := line
  c := t
  t := u

/-- **What `LocalJob.walk` gives at a boundary where the scratch is at rest**, for claim `c` entered at `m0`: the memory
`d`, the ghost state `γ`, the line `line` in the worker's `SCRATCH`. -/
structure Rest [Kraken.Labels] (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (d : DataMem) : Prop where
  claim : ClaimOf D.T D.job.tasks c
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  ghost : GhostOk D.rt D.T γ d
  solid : Solid D γ d
  hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q
  fresh : ∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q
  mem : ∀ q, Shared t D.job.data q → d.get? q = D.mem.get? q
  cellAt : ScratchAt d (scratchCell (D.tbs c.worker) D.off) line
  tok : γ.tok c.worker = lineTok line

end

public section

/-- A byte of a line is in the worker's hands. -/
theorem inWords_line {line : BitVec 64 × Nat} {q : BitVec 64}
    (h : InRange (lineBlock line).1 (lineBlock line).2 q) : InWords (lineTok line) q :=
  ⟨lineBlock line, mem_lineTok.2 ⟨rfl, line_pos h⟩, h⟩

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **The captures in another memory** that has the same bytes at what the closure reads. -/
theorem TCaptureAt.move {d d' : DataMem} {a : BitVec 64} {t : TCapture} (h : TCaptureAt d a t)
    (he : ∀ r ∈ t.reads a, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) : TCaptureAt d' a t := by
  have w0 : ∀ {b v : BitVec 64} {n : Nat}, (b, n) ∈ t.reads a → 8 ≤ n → KeccakF.WordAt d b v →
      KeccakF.WordAt d' b v := fun hr hn hw i hi => by
    have hi8 : i < 8 := by simpa using hi
    exact (he _ hr _ (inRange_self (by omega))).trans (hw i hi)
  have wo : ∀ {b v : BitVec 64} {n : Nat} (o : Nat), (b, n) ∈ t.reads a → o + 8 ≤ n → n ≤ 64 →
      KeccakF.WordAt d (b + BitVec.ofNat 64 o) v → KeccakF.WordAt d' (b + BitVec.ofNat 64 o) v :=
    fun o hr hn hn' hw i hi => by
      have hi8 : i < 8 := by simpa using hi
      exact (he _ hr _ (inRange_off (by omega) (by omega))).trans (hw i hi)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  have ma : (a, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mcl : (t.cl, 16) ∈ t.reads a := by simp [TCapture.reads]
  have mfp : (t.fp, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mvw : (t.view, 24) ∈ t.reads a := by simp [TCapture.reads]
  have mcp : (t.cap, 56) ∈ t.reads a := by simp [TCapture.reads]
  have mtr : (t.pTileRows, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mrw : (t.pRowWords, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mpd : (t.pPad, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mro : (t.pRows, 8) ∈ t.reads a := by simp [TCapture.reads]
  have mst : (t.pStream, 1) ∈ t.reads a := by simp [TCapture.reads]
  refine ⟨w0 ma (by decide) h1, w0 mcl (by decide) h2, wo 8 mcl (by decide) (by decide) h3, w0 mfp (by decide) h4,
    w0 mvw (by decide) h5, wo 8 mvw (by decide) (by decide) h6, wo 16 mvw (by decide) (by decide) h7,
    w0 mcp (by decide) h8, wo 8 mcp (by decide) (by decide) h9, wo 16 mcp (by decide) (by decide) h10,
    wo 24 mcp (by decide) (by decide) h11, wo 32 mcp (by decide) (by decide) h12,
    wo 40 mcp (by decide) (by decide) h13, wo 48 mcp (by decide) (by decide) h14, w0 mtr (by decide) h15,
    w0 mrw (by decide) h16, w0 mpd (by decide) h17, w0 mro (by decide) h18, ?_, h20⟩
  refine (he _ mst _ ?_).trans h19
  have := inRange_self (a := t.pStream) (n := 1) (i := 0) (by decide)
  rwa [show t.pStream + BitVec.ofNat 64 0 = t.pStream from BitVec.add_zero _] at this

variable {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {d : DataMem}

/-- A claim writes in the output. -/
theorem Site.out (h : Site D t) (hco : ClaimOf D.T D.job.tasks c) {q : BitVec 64} (hq : t.ClaimW c q) :
    InRange t.out (8 * t.outLen) q :=
  TCapture.claim_out (T := D.T) h.geom (h.nw (t.out, 8 * t.outLen) List.mem_cons_self)
    ⟨hco.1, Nat.le_trans hco.2.1 h.tasks, hco.2.2⟩ hq

/-- **The job's footprint is what `SegAlloc` needs.** -/
theorem Site.foot (h : Site D t) (hco : ClaimOf D.T D.job.tasks c)
    (hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) : FootOk D t.ClaimW c γ :=
  ⟨fun q hq =>
    have b := h.bytes q (.inr (h.out hco hq))
    ⟨b.1, b.2.1, b.2.2.1, h.off q (.inr (h.out hco hq))⟩, h.cells, hands⟩

/-- The regions of the closure's own code are the claims' or the output. -/
theorem body_sub {r : BitVec 64 × Nat} (hr : r ∈ bodyRegions t D.job.data) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    t.ClaimR D.job.data q ∨ InRange t.out (8 * t.outLen) q := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inr hq
  · refine .inl ⟨r, ?_, hq⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

theorem body_mem {r : BitVec 64 × Nat} (hr : r ∈ bodyRegions t D.job.data) : r ∈ tlmRegions t D.job.data := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

theorem body_tail {r : BitVec 64 × Nat} (hr : r ∈ (bodyRegions t D.job.data).tail) :
    r ∈ (tlmRegions t D.job.data).tail := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

/-- The call has the claim's whole stack. -/
theorem jctx_n (h : Site D t) {σ : RtState} {u : Nat} : (jctx D t c m0 σ line u d).n = D.S := by
  have := h.room
  show 176 + 56 + (D.S - 232) = D.S
  omega

end

section
variable [Host] {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat}
  {d : DataMem}

/-- What the footprint's bytes are at a boundary. -/
theorem Rest.foot (r : Rest D t c m0 γ line d) (h : Site D t) {q : BitVec 64} (hq : jWr D True t.ClaimW c m0 γ q) :
    ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
  foot_facts h.ok (h.foot r.claim r.hands) r.claim r.stk r.ghost r.solid hq

/-- A byte of the worker's line is in its hands. -/
theorem Rest.hand (r : Rest D t c m0 γ line d) {q : BitVec 64}
    (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : InWords (γ.tok c.worker) q := by
  rw [r.tok]
  exact inWords_line hq

/-- **The runtime's precondition** of the claim's call: the one state of `pin`, and the claim's stack. -/
theorem jctx_rt (h : Site D t) (r : Rest D t c m0 γ line d) :
    RtPre (pin D.rt γ.rt (D.tbs c.worker)) D.S (pinSt γ.rt (D.tbs c.worker)) { m0 with dmem := d } := by
  have hcall : SegCall D True t.ClaimW c m0 γ d D.S { m0 with dmem := d } :=
    SegCall.of h.ok (h.foot r.claim r.hands) r.claim r.stk r.pre.2.2.2.1 r.ghost r.solid (fun _ hq => hq)
      (fun _ _ => rfl) r.pre.2.2.2.2.2.2.2.2.2 (j := 0) (BitVec.sub_zero _).symm (Nat.le_refl _)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hcall.pre
  exact ⟨p1, ⟨rfl, p2⟩, p3, p4, p5, p6⟩

/-- **The thread-local clause** of the claim's call, for its worker alone. -/
theorem jctx_tls (h : Site D t) (r : Rest D t c m0 γ line d) :
    TlsScratch (pinSt γ.rt (D.tbs c.worker)) 1 (fun _ => D.tbs c.worker) D.off (fun _ => line) d := by
  have O := h.ok
  have hco := r.claim
  obtain ⟨-, -, -, -, -, t6, t7⟩ := O.tls c.worker hco.2.2
  have word : ∀ q, ThreadWord (fun _ => D.tbs c.worker) 0 q → ThreadWord D.tbs c.worker q := fun q hq =>
    hq.elim .inl fun hq => absurd hq.1 (Nat.lt_irrefl _)
  have wordRt : ∀ q, ThreadWord D.tbs c.worker q → ¬ RtMem D.σ D.T D.lines D.mem q := fun q hq hr => by
    obtain ⟨k1, k2, -⟩ := t6 q hq
    rcases hr with hr | hr | ⟨i, hi, hr⟩
    · exact k2 hr
    · exact not_isSome hr k1
    · exact t7 q (.inr hq) _ ((O.tls i hi).2.1 (line_pos hr)) hr
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨r.cellAt, fun hp => ?_, fun j hj hne => absurd (by omega) hne, fun q hq => ⟨?_, fun hl => ?_⟩, rfl,
    fun q hq => ?_, fun q hq b hb hin => ?_⟩
  · exact r.ghost.2.1 _ hco.2.2 _ (by rw [r.tok]; exact mem_lineTok.2 ⟨rfl, hp⟩)
  · exact (r.foot h (.inr (.inr (.inl ⟨trivial, hq⟩)))).2.2.1
  · exact O.cell_src hco.2.2 hq (src_iff.2 (r.hands q (r.hand hl)))
  · obtain ⟨k1, -, k3⟩ := t6 q (word q hq)
    obtain ⟨p1, p2, -⟩ := r.solid q k1 (wordRt q (word q hq))
    exact ⟨p1, p2, fun j _ => k3 c.worker hco.2.2⟩
  · by_cases hold : b ∈ D.σ.live
    · exact t7 q (hq.imp_right (word q)) b hold hin
    · have hr := r.fresh b hb hold q hin
      exact hq.elim (fun hq => O.cell_src hco.2.2 hq (src_iff.2 hr)) fun hq => wordRt q (word q hq) hr

/-- **The closure's own regions** at a boundary: off the claim's stack and its scratch, data memory, none of the
runtime's. -/
theorem Rest.reg (r : Rest D t c m0 γ line d) (h : Site D t) {q : BitVec 64}
    (hq : t.ClaimR D.job.data q ∨ InRange t.out (8 * t.outLen) q) :
    ¬ scratchRet m0 D.S q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 ∧
      ¬ InScratch (scratchCell (D.tbs c.worker) D.off) line q := by
  obtain ⟨b1, b2, b3, -, b5⟩ := h.bytes q (hq.imp_left .inl)
  obtain ⟨p1, p2, -⟩ := r.solid q b2 b3
  exact ⟨fun hs => b1 (LocalJob.scratch_local r.stk r.claim hs), p1, p2, h.off q hq,
    fun hs => hs.elim (b5 _ r.claim.2.2) fun hs => b3 (r.hands q (r.hand hs))⟩

/-- `Ok`, clause by clause. -/
theorem Ok.intro {x : Ctx} (h1 : x.m0.df = false) (h2 : RtPre x.rt x.n x.σ0 x.m0) (h3 : 0 < x.T)
    (h4 : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem) (h5 : TCaptureAt x.m0.dmem x.a x.c)
    (h6 : x.c.Geometry) (h7 : (reg x.m0 .rdx).toNat ≤ x.c.tiles) (h8 : Mapped x.m0.dmem x.c.out (8 * x.c.outLen))
    (h9 : Mapped x.m0.dmem x.c.msg (8 * x.c.msgLen)) (h10 : ∀ r ∈ bodyRegions x.c x.a, NoWrap r.1 r.2)
    (h11 : ∀ r ∈ (bodyRegions x.c x.a).tail, Apart x.c.out (8 * x.c.outLen) r.1 r.2)
    (h12 : ∀ r ∈ bodyRegions x.c x.a, ∀ p, InRange r.1 r.2 p → ¬ scratchRet x.m0 x.n p ∧ ¬ x.σ0.own p ∧
      GotApart p 1 ∧ ∀ i < x.T, ¬ InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p)
    (h13 : ∀ i < x.T, ∀ p, InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p → ¬ scratchRet x.m0 x.n p)
    (h14 : ∀ p, InScratch (scratchCell (x.tbs 0) x.off) (x.lines 0) p → GotApart p 1)
    (h15 : x.c.out.toNat % 8 = 0) : Ok x :=
  ⟨h1, h2, h3, h4, h5, h6, fun _ => h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- **The captures** at a boundary. -/
theorem jctx_cap (h : Site D t) (r : Rest D t c m0 γ line d) : TCaptureAt d (reg m0 .rdi) t := by
  rw [show reg m0 .rdi = D.job.data from r.pre.1]
  exact h.cap.move fun q hq p hp =>
    r.mem p (.inl ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), hp⟩)

/-- **The regions' clause** at a boundary. -/
theorem jctx_regions (h : Site D t) (r : Rest D t c m0 γ line d) :
    ∀ q ∈ bodyRegions t (reg m0 .rdi), ∀ p, InRange q.1 q.2 p → ¬ scratchRet m0 D.S p ∧ ¬ γ.rt.own p ∧
      GotApart p 1 ∧ ∀ i < 1, ¬ InScratch (scratchCell (D.tbs c.worker) D.off) line p := by
  rw [show reg m0 .rdi = D.job.data from r.pre.1]
  intro q hq p hp
  obtain ⟨k1, -, k3, k4, k5⟩ := r.reg h (body_sub hq hp)
  exact ⟨k1, k3, k4, fun _ _ => k5⟩

/-- The worker's scratch is off the claim's stack. -/
theorem Rest.scratch_off (r : Rest D t c m0 γ line d) (h : Site D t) {p : BitVec 64}
    (hp : InScratch (scratchCell (D.tbs c.worker) D.off) line p) : ¬ scratchRet m0 D.S p := fun hs => by
  have hl := LocalJob.scratch_local r.stk r.claim hs
  exact hp.elim (fun hp => h.ok.cell_loc r.claim.2.2 hp hl) fun hp =>
    h.ok.loc_src hl (src_iff.2 (r.hands p (r.hand hp)))

/-- The worker's scratch is off the GOT slots. -/
theorem Rest.scratch_got (r : Rest D t c m0 γ line d) (h : Site D t) {p : BitVec 64}
    (hp : InScratch (scratchCell (D.tbs c.worker) D.off) line p) : GotApart p 1 := by
  refine (r.foot h (hp.elim (fun hp => .inr (.inr (.inl ⟨trivial, hp⟩))) fun hp => ?_)).2.2.2
  obtain ⟨b, hb, hq⟩ := r.hand hp
  exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hq⟩))

/-- **A claim at a boundary is a call of the closure.** -/
theorem jctx_ok (h : Site D t) (r : Rest D t c m0 γ line d) (u : Nat) : Ok (jctx D t c m0 γ.rt line u d) := by
  have hn := jctx_n (c := c) (m0 := m0) (line := line) (d := d) h (σ := γ.rt) (u := u)
  have hrt := jctx_rt h r
  have hreg := jctx_regions h r
  have hoff := fun p => Rest.scratch_off (p := p) r h
  have hcap := jctx_cap h r
  have htls := jctx_tls h r
  rw [← hn] at hrt hreg hoff
  have msg : (t.msg, 8 * t.msgLen) ∈ (tlmRegions t D.job.data).tail := List.mem_cons_self
  have rdi : reg m0 .rdi = D.job.data := r.pre.1
  refine Ok.intro r.pre.2.2.2.2.2.2.2.2.2 hrt Nat.one_pos htls hcap h.geom ?_
    (fun i hi => (r.reg h (.inr (inRange_self hi))).2.1)
    (fun i hi => (r.reg h (.inl ⟨_, msg, inRange_self hi⟩)).2.1) ?_ ?_ hreg (fun _ _ p hp => hoff p hp)
    (fun p hp => r.scratch_got h hp) h.align
  · show (reg m0 .rdx).toNat ≤ t.tiles
    rw [r.pre.2.2.1]
    exact Nat.le_trans r.claim.2.1 h.tasks
  · show ∀ q ∈ bodyRegions t (reg m0 .rdi), NoWrap q.1 q.2
    rw [rdi]
    exact fun q hq => h.nw q (body_mem hq)
  · show ∀ q ∈ (bodyRegions t (reg m0 .rdi)).tail, Apart t.out (8 * t.outLen) q.1 q.2
    rw [rdi]
    exact fun q hq => h.apart q (body_tail hq)

/-- The index clause at the claim's own stack. -/
theorem jctx_idx (h : Site D t) (r : Rest D t c m0 γ line d) (u : Nat) : Idx (jctx D t c m0 γ.rt line u d) := by
  have tl : ∀ {q}, InRange tlsIndex 16 q → t.ClaimR D.job.data q := fun hq =>
    ⟨(tlsIndex, 16), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  have same : ∀ i < 16, d.get? (tlsIndex + BitVec.ofNat 64 i) = D.mem.get? (tlsIndex + BitVec.ofNat 64 i) :=
    fun i hi => r.mem _ (.inl (tl (inRange_self hi)))
  obtain ⟨h1, h2, h3, h4⟩ := h.tls
  refine ⟨⟨fun i hi => ?_, h2, LocalJob.wordAt_congr h3 fun i hi => ?_, h4⟩, fun p hp hs => ?_⟩
  · show (d.get? _).isSome
    rw [same i hi]
    exact h1 i hi
  · show d.get? (tlsIndex + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same (8 + i) (by omega)
  · rw [jctx_n h] at hs
    exact (h.bytes p (.inl (.inl (tl hp)))).1 (LocalJob.scratch_local r.stk r.claim hs)

omit [Host] in
/-- **Two readings of one cell give one line.** -/
theorem line_eq {d d' : DataMem} {cell : BitVec 64} {l l' : BitVec 64 × Nat} {f len : Nat} (h : ScratchAt d cell l)
    (h' : ScratchF d' cell l' f len)
    (hs : ∀ i < 24, d'.get? (cell + BitVec.ofNat 64 i) = d.get? (cell + BitVec.ofNat 64 i)) : l' = l := by
  have w8 := LocalJob.wordAt_congr h.2.1 (d' := d') fun i hi => by
    show d'.get? (cell + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = d.get? (cell + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs (8 + i) (by omega)
  have w16 := LocalJob.wordAt_congr h.2.2.1 (d' := d') fun i hi => by
    show d'.get? (cell + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
      d.get? (cell + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs (16 + i) (by omega)
  exact Prod.ext (BitVec.eq_of_toNat_eq (h'.2.2.1.2.symm.trans w16.2)) (h'.2.1.2.symm.trans w8.2)

/-- **The line that a step gives is in the worker's hands**, if it is not empty: the pinned runtime has one state, and
in it the bytes of the new line are live, so they are the old line's. -/
theorem line_pin (r : Rest D t c m0 γ line d) {u : Nat} {m : MachineData} {l : BitVec 64 × Nat} {len f : Nat}
    (hIn : RtIn (jctx D t c m0 γ.rt line u d) m l len f) (hp : 0 < l.2) : γ.tok c.worker = lineTok l := by
  obtain ⟨σ, hrt, -, -, hR⟩ := hIn
  obtain rfl : σ = pinSt γ.rt (D.tbs c.worker) := hrt.1.1
  have hla := r.ghost.1.2.1
  have hb : lineBlock l ∈ γ.rt.live := by
    have h0 := (hR.1 0 Nat.one_pos).1
    rw [lines0_zero] at h0
    exact h0 hp
  -- its first byte is one of the old line's
  have h0 : 0 < (lineBlock l).2 := by
    unfold lineBlock lineBytes
    dsimp only
    omega
  have hin := inRange_self (a := (lineBlock l).1) h0
  have hold : InRange (lineBlock line).1 (lineBlock line).2 ((lineBlock l).1 + BitVec.ofNat 64 0) := by
    rcases hR.2.1 0 Nat.one_pos _ (by rw [lines0_zero]; exact hin) with ho | ho | ⟨_, _, ho⟩
    · exact absurd ho (hla.1 _ hb 0 h0)
    · exact absurd (BarFix.mapped (hla.2.2 _ hb).1 hin) (not_isSome ho)
    · exact ho
  have hl0 := line_pos hold
  have hb0 : lineBlock line ∈ γ.rt.live :=
    r.ghost.2.1 _ r.claim.2.2 _ (by rw [r.tok]; exact mem_lineTok.2 ⟨rfl, hl0⟩)
  have e : lineBlock l = lineBlock line :=
    Classical.byContradiction fun hne => live_not_both hla hb hb0 hne hin hold
  rw [r.tok]
  unfold lineTok
  rw [ite_eq_left hp, ite_eq_left hl0, e]

end

/-! ## The footprint -/

section
variable [Host] {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat}
  {d : DataMem} {u : Nat}

/-- **The claim's steps** with its footprint. -/
@[expose] def jConf (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (γ : Ghost) : X64.Conf :=
  X64.Conf.claim D.rt (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ) (jWr D True t.ClaimW c m0 γ)

/-- A byte of the footprint. -/
theorem jConf_wr {q : BitVec 64} (h : jWr D True t.ClaimW c m0 γ q) : (jConf D t c m0 γ).Wr q := h

/-- What a claim may write, it may read. -/
theorem jConf_rd {q : BitVec 64} (h : (jConf D t c m0 γ).Wr q) : (jConf D t c m0 γ).Rd q :=
  show jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ q from .inr (.inr h)

theorem jConf_stack (h : Site D t) {σ : RtState} {q : BitVec 64}
    (hq : scratchRet m0 (jctx D t c m0 σ line u d).n q) : (jConf D t c m0 γ).Wr q := by
  rw [jctx_n h] at hq
  exact jConf_wr (.inr (.inl hq))

theorem jConf_shared {q : BitVec 64} (h : Shared t D.job.data q) : (jConf D t c m0 γ).Rd q :=
  show jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ q from .inl h

theorem jConf_tok {q : BitVec 64} (h : InWords (γ.tok c.worker) q) : (jConf D t c m0 γ).Wr q :=
  let ⟨b, hb, hq⟩ := h
  jConf_wr (.inr (.inr (.inr ⟨b, hb, .inl trivial, hq⟩)))

/-- The regions the closure only reads are shared. -/
theorem ro_shared (r : reg m0 .rdi = D.job.data) {σ : RtState} {q : BitVec 64}
    (h : ∃ b ∈ roRegions (jctx D t c m0 σ line u d), InRange b.1 b.2 q) : Shared t D.job.data q := by
  obtain ⟨b, hb, hq⟩ := h
  have hb' : b ∈ (bodyRegions t (reg m0 .rdi)).tail := hb
  rw [r] at hb'
  exact .inl ⟨b, body_tail hb', hq⟩

/-- **The closure's own bytes are the claim's.** -/
theorem body_in (h : Site D t) (r : reg m0 .rdi = D.job.data) {σ : RtState} :
    BodyIn (jConf D t c m0 γ) (jctx D t c m0 σ line u d) where
  rd q hq := by
    rcases hq with hq | hq | hq | hq | hq
    · exact jConf_rd (jConf_stack h hq)
    · exact jConf_rd (jConf_wr (.inr (.inr (.inl ⟨trivial, hq⟩))))
    · exact jConf_shared (ro_shared r hq)
    · exact jConf_shared (.inr ⟨"memcpy", by simp [slotSyms], hq⟩)
    · exact jConf_shared (.inr ⟨"memset", by simp [slotSyms], hq⟩)
  wr q hq := hq.elim (jConf_stack h) fun hq => jConf_wr (.inr (.inr (.inl ⟨trivial, hq⟩)))

/-- **The bytes of a line in the worker's hands are the claim's.** -/
theorem line_in (h : Site D t) (r : reg m0 .rdi = D.job.data) (h16 : (rspOf m0).toNat % 16 = 8) {σ : RtState} {l : BitVec 64 × Nat}
    (hl : γ.tok c.worker = lineTok l) : LineIn (jConf D t c m0 γ) (jctx D t c m0 σ line u d) l :=
  { body_in h r with
    ln := fun q hq =>
      have hw : (jConf D t c m0 γ).Wr q := jConf_tok (by rw [hl]; exact inWords_line hq)
      ⟨jConf_rd hw, hw⟩
    al := h16 }

/-- **What the lane loop writes**, with its buffer in a line in the worker's hands that has room for the tile. -/
theorem lane_wr {σ : RtState} {l : BitVec 64 × Nat} (hl : γ.tok c.worker = lineTok l) (hc : t.chunk ≤ 8 * l.2)
    {q : BitVec 64} (hq : LaneWr (jctx D t c m0 σ line u d) l.1 q) : (jConf D t c m0 γ).Wr q := by
  refine jConf_tok ?_
  rw [hl]
  refine inWords_line ?_
  have hq' : (q - l.1).toNat < 8 * t.chunk := hq
  show (q - l.1).toNat < 64 * l.2
  omega

/-- **What the lane loop reads.** -/
theorem lane_rd (h : Site D t) (r : reg m0 .rdi = D.job.data) {σ : RtState} {l : BitVec 64 × Nat}
    (hx : Ok (jctx D t c m0 σ line u d)) (hl : γ.tok c.worker = lineTok l) (hc : t.chunk ≤ 8 * l.2)
    {q : BitVec 64} (hq : LaneRd (jctx D t c m0 σ line u d) l.1 q) : (jConf D t c m0 γ).Rd q := by
  have hb : BodyIn (jConf D t c m0 γ) (jctx D t c m0 σ line u d) := body_in h r
  rcases hq with hq | hq | hq | hq | hq | hq
  · have hs := (hx.frameByte hq).2.1
    rw [BarFix.at_off] at hs
    exact jConf_rd (jConf_stack h hs)
  · exact hb.rd q (.inr (.inl hq))
  · exact hb.rd q (.inr (.inr (.inl hq)))
  · exact hb.rd q (.inr (.inr (.inr (.inl hq))))
  · exact hb.rd q (.inr (.inr (.inr (.inr hq))))
  · exact jConf_rd (lane_wr hl hc hq)

/-- **The copy out's bytes are the claim's**, for one of its tiles. -/
theorem copy_in (h : Site D t) (r : reg m0 .rdi = D.job.data) (h16 : (rspOf m0).toNat % 16 = 8) {σ : RtState} {l : BitVec 64 × Nat}
    (hx : Ok (jctx D t c m0 σ line u d)) (hl : γ.tok c.worker = lineTok l) (hc : t.chunk ≤ 8 * l.2)
    (h1 : c.start ≤ u) (h2 : u < c.stop) :
    CopyIn (jConf D t c m0 γ) (jctx D t c m0 σ line u d) l.1 := by
  have wr : ∀ q, CopyWr (jctx D t c m0 σ line u d) q → (jConf D t c m0 γ).Wr q := fun q hq =>
    hq.elim (jConf_stack h) fun hq => jConf_wr (.inl ⟨u, h1, h2, hq⟩)
  exact ⟨fun q hq => hq.elim (lane_rd h r hx hl hc) fun hq => jConf_rd (wr q hq), wr, h16⟩

end

end

#guard_axioms jctx_ok
#guard_axioms jctx_idx
#guard_axioms line_pin
#guard_axioms copy_in

end ProverX64V3Clmul.Ntt.Transpose
