module

public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.SegCalls
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Contract.Commit.RoomRealloc
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A claim that runs alone, with room in the heap

`LocalJob.lone` runs a claim to its return or to a stop, as each allocation can fail. Here the heap has room for the
claim's allocations, so none fails, and the run reaches the return.

- `RoomLib`: the C library's contracts for the runtimes `R r` with room for `r` bytes. The room is a fact of the memory.
- `RoomEnd`: the end of a segment: a boundary, or a call. A call of `posix_memalign` is for at most `C` bytes, and only
  its returns with a block need to reach the next boundary.
- `RoomLib.segEnd`: the call is a run of the library's code, which takes at most `alignedRoom C` bytes of the room.
- `LocalJob.lone_room`: the claim's run, from boundaries `Ok` that follow no failed allocation.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Contract.Commit.Room

set_option Elab.async false

@[expose] public section

/-- **The C library with room in the heap**, on the thread whose block of thread-local storage is at `tb`: `R r` is the
runtime `rt` with room for `r` bytes, which the memory alone says (`room`). An aligned allocation of `n` bytes takes
`alignedRoom n` of the room and does not fail. The other calls keep the room. -/
structure RoomLib [Host] (rt : Runtime) (R : Nat → Runtime) (tb : BitVec 64) : Prop where
  lone : LoneLib rt tb
  weak : ∀ r, Weaker (R r) rt
  mono : ∀ {a b}, a ≤ b → Weaker (R b) (R a)
  room : ∀ r σ σ' d, (R r).Inv σ d → rt.Inv σ' d → (R r).Inv σ' d
  free : ∀ r, FreeSpec (R r) rt.budget
  tls : ∀ r, TlsGetAddrSpec (R r) rt.budget tb
  cxa : ∀ r, CxaThreadAtexitSpec (R r) rt.budget
  memalign : ∀ k n a, k ≤ 12 → PosixMemalignTo (R (alignedRoom n + a)) (R a) False rt.budget (2 ^ k) n

/-- **The end of a segment where allocations do not fail**: a boundary, a call of `free` or of a function that allocates
nothing, or a call of `posix_memalign` for at most `C` bytes, of which only the returns with a block count. -/
def RoomEnd [Kraken.Labels] (rt : Runtime) (tb : BitVec 64) (C : Nat) (Rd Wr : BitVec 64 → Prop)
    (G : (BitVec 64 → Prop) → MachineState → Prop) (st : MachineState) : Prop :=
  G (fun _ => False) st ∨ FreeIn rt Rd Wr st G ∨ QuietIn rt tb Rd Wr st (G fun _ => False) ∨
    ∃ k n, k ≤ 12 ∧ n ≤ C ∧ AlignedIn rt k n Rd Wr st fun st' =>
      (reg st'.data .rax).setWidth 32 = 0 → G (fun _ => False) st'

end

public section

section
variable [Kraken.Labels] {rt rt' : Runtime} {S : Nat} {σ σ' : RtState} {G Rel : BitVec 64 → Prop} {m m' : MachineData}

theorem RtPostRel.weak (hw : Weaker rt rt') (h : RtPostRel rt S σ σ' G Rel m m') : RtPostRel rt' S σ σ' G Rel m m' :=
  ⟨h.1, hw _ _ h.2.1, h.2.2⟩

theorem RtPre.inv (h : RtPre rt S σ m) (hi : rt'.Inv σ m.dmem) : RtPre rt' S σ m := ⟨h.1, hi, h.2.2⟩

theorem RoomEnd.mono {tb : BitVec 64} {C : Nat} {Rd Wr : BitVec 64 → Prop}
    {G G' : (BitVec 64 → Prop) → MachineState → Prop} {st : MachineState} (hG : ∀ fr st', G fr st' → G' fr st')
    (h : RoomEnd rt tb C Rd Wr G st) : RoomEnd rt tb C Rd Wr G' st := by
  rcases h with h | ⟨S, σ, k, h1, h2, h3, h4, h5, h⟩ | h | ⟨k, n, h1, h2, h⟩
  · exact .inl (hG _ _ h)
  · exact .inr (.inl ⟨S, σ, k, h1, h2, h3, h4, h5, fun st' h' => hG _ _ (h st' h')⟩)
  · exact .inr (.inr (.inl (h.mono fun _ h => hG _ _ h)))
  · exact .inr (.inr (.inr ⟨k, n, h1, h2, h.mono fun _ h e => hG _ _ (h e)⟩))

end

section
variable [Host] {rt : Runtime} {R : Nat → Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}

/-- **The call that ends a segment** is a run of the library's code, and it leaves room for `a` bytes. -/
theorem RoomLib.segEnd (L : RoomLib rt R tb) {σ₀ : RtState} {C a r : Nat}
    {G : (BitVec 64 → Prop) → MachineState → Prop} (hI : (R r).Inv σ₀ st.data.dmem) (hr : alignedRoom C + a ≤ r)
    (h : RoomEnd (rt.at σ₀) tb C Rd Wr G st) :
    Eventually (step1 Host.exe) (fun st' => ∃ fr σ', G fr st' ∧ (R a).Inv σ' st'.data.dmem) st := by
  have hw : ∀ r, Weaker (R r) (rt.at σ₀) := L.weak
  have ha : a ≤ r := by omega
  rcases h with h | ⟨S, σ, n, ⟨hb, e⟩, hpc, hpre, hdf, -, hpost⟩ | h | ⟨k, n, hk, hn, he, en, S, σ, ⟨hb, e⟩, hpc, hpre,
    hdf, -, -, hpost⟩
  · exact .done _ ⟨_, σ₀, h, L.mono ha _ _ hI⟩
  · obtain rfl : σ = σ₀ := e
    have F : FreeSpec (R r) S := (L.free r).up hb
    refine (call_at (F σ n) hpc ⟨⟨RtPre.inv hpre.1 hI, hpre.2⟩, hdf⟩).monoR fun st' h => ?_
    obtain ⟨h1, h2, ⟨σ', hc, hh⟩, h4⟩ := h
    refine ⟨_, σ', hpost st' ⟨h1, h2, ⟨σ', hc.imp (fun ⟨x, y, z⟩ => ⟨x, RtPostRel.weak (hw r) y, z⟩)
      fun ⟨x, y, z⟩ => ⟨x, RtPostRel.weak (hw r) y, z⟩, hh⟩, h4⟩, L.mono ha _ _ ?_⟩
    exact hc.elim (fun h => h.2.1.2.1) fun h => h.2.1.2.1
  · rcases h with ⟨S, σ, ⟨hb, e⟩, hpc, hpre, hmap, hnw, hdf, -, -, hpost⟩ | ⟨S, σ, ⟨hb, e⟩, hpc, hpre, hdf, hdso, -, hpost⟩
    · obtain rfl : σ = σ₀ := e
      have F : TlsGetAddrSpec (R r) S tb := (L.tls r).up hb
      obtain ⟨m, pc⟩ := st
      change pc = _ at hpc
      subst hpc
      refine Eventually.bindR (L.lone.plt m (hpre.2.2.2.2.1.1 _ (by simp [runtimeSyms])).1) fun s e => ?_
      subst e
      refine (F σ m ⟨RtPre.inv hpre hI, hmap, hnw, hdf⟩).monoR fun st' h => ?_
      obtain ⟨h1, h2, ⟨σ', hp, h3⟩, h4⟩ := h
      exact ⟨_, σ', hpost st' ⟨h1, h2, ⟨σ', RtPostRel.weak (hw r) hp, h3⟩, h4⟩, L.mono ha _ _ hp.2.1⟩
    · obtain rfl : σ = σ₀ := e
      have F : CxaThreadAtexitSpec (R r) S := (L.cxa r).up hb
      refine (call_at (F σ) hpc ⟨RtPre.inv hpre hI, hdf, hdso⟩).monoR fun st' h => ?_
      obtain ⟨h1, h2, ⟨σ', hp, h3⟩, h4⟩ := h
      exact ⟨_, σ', hpost st' ⟨h1, h2, ⟨σ', RtPostRel.weak (hw r) hp, h3⟩, h4⟩, L.mono ha _ _ hp.2.1⟩
  · obtain rfl : σ = σ₀ := e
    have F : PosixMemalignTo (R (alignedRoom n + a)) (R a) False S (2 ^ k) n := (L.memalign k n a hk).up hb
    refine (call_at (F σ) hpc ⟨⟨RtPre.inv hpre.1 (L.mono ?_ _ _ hI), hpre.2⟩, he, en, hdf⟩).monoR fun st' h => ?_
    · unfold alignedRoom at hr ⊢
      omega
    obtain ⟨h1, h2, ⟨⟨σ', hc, hh⟩, hf⟩, h4⟩ := h
    have h0 : (reg st'.data .rax).setWidth 32 = 0 := Classical.byContradiction fun hx => hf (.inl hx)
    obtain ⟨-, q, hp, hq⟩ := hc.resolve_right fun hx => hx.1 h0
    exact ⟨_, σ', hpost st' ⟨h1, h2, ⟨σ', .inl ⟨h0, q, RtPostRel.weak (hw a) hp, hq⟩, hh⟩, h4⟩ h0, hp.2.1⟩

end

section
variable [Host] {D : Disp} {A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B Ok : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
  {K : List (BitVec 64 × Nat)} {γ : Ghost} {d : DataMem} {Rm : Nat → Runtime} {C : Nat}

/-- **The segments of claim `c` where allocations do not fail**: from each boundary `Ok`, with what `LocalJob.walk` has
of the ghost state, to the end of the segment (`RoomEnd`). No stop is among the ends. -/
@[expose] def RoomWalk (D : Disp) (A : Prop) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (Ok : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (C : Nat) (c : Claim)
    (m0 : MachineData) : Prop :=
  ∀ i γ st, i < n c → Ok c m0 i (γ.tok c.worker) st → GhostOk D.rt D.T γ st.data.dmem →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q) →
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True R W c m0 γ) (jWr D True W c m0 γ))
      (RoomEnd (D.rt.at γ.rt) (D.tbs c.worker) C (jRd D True R W c m0 γ) (jWr D True W c m0 γ)
        (SegPost D True A W Q n Ok c m0 i γ st)) st

/-- A segment's end for boundaries that imply others. -/
theorem segPost_imp {U : Prop} {i : Nat}
    {B B' : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    {st st' : MachineState} {fr : BitVec 64 → Prop} (hB : ∀ tk, B c m0 (i + 1) tk st' → B' c m0 (i + 1) tk st')
    (h : SegPost D U A W Q n B c m0 i γ st fr st') : SegPost D U A W Q n B' c m0 i γ st fr st' :=
  let ⟨γ', bs, h1, h2⟩ := h
  ⟨γ', bs, hB _ h1, h2⟩

/-- The claim's footprint is none of the runtime's memory. -/
theorem Lone.unown (h : Lone D W c m0 K γ d) (J : LocalJob D True A R W Q n B) (E : LocalJob.EntryOk D)
    (hc : ClaimOf D.T D.job.tasks c) (hsp : rspOf m0 = D.stk c.worker) {q : BitVec 64}
    (hq : jWr D True W c m0 γ q) : ¬ γ.rt.own q := fun ho => by
  have hs := h.since.own q ho
  rcases LocalJob.jWr_cases hq with hq | hq | ⟨-, hq⟩ | ⟨b, hb, hq⟩
  · exact (J.bytes c q hc (.inr hq)).2.2.1 (src_iff.1 hs)
  · exact E.loc_src (LocalJob.scratch_local hsp hc hq) hs
  · exact E.cell_src hc.2.2 hq hs
  · exact (SlotJob.live_plain h.ghost (h.ghost.2.1 _ hc.2.2 b hb) hq).2.1 ho

/-- The run from boundary `i`, by the segments left. -/
theorem LocalJob.lone_room_from (J : LocalJob D True A R W Q n B) (L : RoomLib D.rt Rm (D.tbs c.worker))
    (E : LocalJob.EntryOk D) (hc : ClaimOf D.T D.job.tasks c) (hsp : rspOf m0 = D.stk c.worker)
    (hwalk : RoomWalk D A R W Q n Ok C c m0) (a : Nat) :
    ∀ (j i : Nat) (γ : Ghost) (st : MachineState) (r : Nat), i + j + 1 = n c → Ok c m0 i (γ.tok c.worker) st →
      Lone D W c m0 [] γ st.data.dmem → (Rm r).Inv γ.rt st.data.dmem → (j + 1) * alignedRoom C + a ≤ r →
      Eventually (step1 Host.exe) (fun st' => ∃ γ' bs, Ok c m0 (n c) (γ'.tok c.worker) st' ∧
        Lone D W c m0 bs γ' st'.data.dmem ∧ Q c bs st'.data.dmem ∧ (Rm a).Inv γ'.rt st'.data.dmem) st := by
  intro j
  induction j with
  | zero =>
    intro i γ st r hi hB h hI hr
    refine (L.lone.quiet (run_kept (hwalk i γ st (by omega) hB h.ghost (fun q h1 h2 => ?_)
      (fun q hq => h.tok hc.2.2 hq)
      fun b hb hn q hq => src_iff.1 (h.since.born b hb hn q hq)))).bindR fun s ⟨hs, hso, _⟩ => ?_
    · exact ⟨h.since.kept q (fun hx => h2 (src_iff.1 hx)) h1, fun ho => h2 (src_iff.1 (h.since.own q ho)),
        fun hg => h2 (h.gone q hg)⟩
    have hI' : (Rm r).Inv γ.rt s.data.dmem := (Rm r).inv_frame _ _ _ hI fun q ho =>
      hso q fun hq => h.unown J E hc hsp hq ho
    refine (L.segEnd hI' (a := a) (by omega) hs).monoR fun s' ⟨fr, σ', hs', hr'⟩ => ?_
    obtain ⟨γ', bs, h1, h2, h3⟩ := h.step hc.2.2 rfl hs'
    have hi : i + 1 = n c := hi
    rw [ite_eq_left hi] at h3
    rw [hi] at h1
    exact ⟨γ', bs, h1, h2, h3, L.room a _ _ _ hr' h2.ghost.1.1⟩
  | succ j ih =>
    intro i γ st r hi hB h hI hr
    refine (L.lone.quiet (run_kept (hwalk i γ st (by omega) hB h.ghost (fun q h1 h2 => ?_)
      (fun q hq => h.tok hc.2.2 hq)
      fun b hb hn q hq => src_iff.1 (h.since.born b hb hn q hq)))).bindR fun s ⟨hs, hso, _⟩ => ?_
    · exact ⟨h.since.kept q (fun hx => h2 (src_iff.1 hx)) h1, fun ho => h2 (src_iff.1 (h.since.own q ho)),
        fun hg => h2 (h.gone q hg)⟩
    have hI' : (Rm r).Inv γ.rt s.data.dmem := (Rm r).inv_frame _ _ _ hI fun q ho =>
      hso q fun hq => h.unown J E hc hsp hq ho
    refine (L.segEnd hI' (a := (j + 1) * alignedRoom C + a) (by rw [Nat.succ_mul] at hr; omega) hs).bindR
      fun s' ⟨fr, σ', hs', hr'⟩ => ?_
    obtain ⟨γ', bs, h1, h2, h3⟩ := h.step hc.2.2 rfl hs'
    rw [ite_eq_right (by omega)] at h3
    subst h3
    exact ih (i + 1) γ' s' _ (by omega) h1 h2 (L.room _ _ _ _ hr' h2.ghost.1.1) (Nat.le_refl _)

/-- **A claim of a `LocalJob` alone, with room in the heap** for one allocation of `C` bytes in each segment and for `a`
bytes more: it runs to its return, and room for `a` bytes is left. `Ok` are the boundaries that follow no failed
allocation, `hwalk` the segments between them. -/
theorem LocalJob.lone_room (J : LocalJob D True A R W Q n B) (hT : D.T = 1) (L : RoomLib D.rt Rm (D.tbs c.worker))
    (E : LocalJob.EntryOk D) (hwalk : RoomWalk D A R W Q n Ok C c m0)
    (hOk : ∀ i tk st, Ok c m0 i tk st → B c m0 i tk st) (hst : ∀ tk st, B c m0 0 tk st → Ok c m0 0 tk st)
    (hc : ClaimOf D.T D.job.tasks c)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) {T : Nat} (h0 : 0 < T) (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ W c q ∧ ¬ scratchRet m0 D.S q) {a : Nat} (hroom : (Rm (n c * alignedRoom C + a)).Inv D.σ D.mem) :
    Eventually (step1 Host.exe) (fun st => LoneEnd D T W Q c m0 st ∧ ∃ σ', (Rm a).Inv σ' st.data.dmem)
      ⟨m0, D.job.entry⟩ := by
  have hw : c.worker = 0 := by
    have := hc.2.2
    omega
  have g0 : GhostOk D.rt D.T (loneGhost D) D.mem := by
    refine ⟨E.rt, fun w hw b hb => ?_, fun w hw w' hw' hne => absurd (show w = w' by omega) hne, fun _ hq => hq.elim⟩
    obtain ⟨rfl, hpos⟩ := mem_lineTok.1 hb
    exact (E.tls w hw).2.1 hpos
  have hB := J.start c m0 (lineTok (D.lines c.worker)) hc hpre hsp hid (fun _ _ => by rw [hm])
    (fun _ _ hq => by rw [hm]; exact hq) ⟨D.lines c.worker, by rw [hm]; exact (E.tls _ hc.2.2).1, rfl⟩
  have hn := J.pos c
  refine (J.lone_room_from L E hc hsp hwalk a (n c - 1) 0 (loneGhost D) ⟨m0, D.job.entry⟩ (n c * alignedRoom C + a)
    (by omega) (hst _ _ hB) ⟨by
    show GhostOk D.rt D.T (loneGhost D) m0.dmem
    rw [hm]
    exact g0, by
    show Since D.T (loneGhost D) (loneGhost D) [] D.mem m0.dmem
    rw [hm]
    exact Since.refl _ _ _, fun _ hq => hq.elim, fun _ _ => by
      show m0.dmem.get? _ = _
      rw [hm]⟩ (by
    show (Rm _).Inv D.σ m0.dmem
    rw [hm]
    exact hroom) (Nat.le_of_eq (by rw [Nat.sub_add_cancel hn]))).monoR fun st ⟨γ, bs, h1, h2, h3, h4⟩ => ⟨?_, _, h4⟩
  obtain ⟨r1, r2, r3, r4, line, r5, r6⟩ := J.done c m0 _ st hc (hOk _ _ _ h1)
  rw [hw] at r5 r6
  obtain ⟨hs, hg, hr⟩ := h2.up hT hw h0 ht ⟨line, r5, r6⟩ hoff
  rw [← hm] at hs ht
  obtain ⟨lines', -, e1, e2, e3, e4⟩ := end_runtime (m := m0) ht hs hg hr
  exact ⟨r1, r2, r3, r4, by rw [hm]; exact h2.same, bs, γ.rt, lines', h3, e1, e2, e3, e4⟩

end

end

#guard_axioms RoomLib.segEnd
#guard_axioms LocalJob.lone_room

end ProverAsm.Runtime
