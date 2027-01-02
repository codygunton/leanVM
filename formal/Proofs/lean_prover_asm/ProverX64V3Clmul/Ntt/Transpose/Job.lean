module

public import ProverX64V3Clmul.Ntt.Transpose.JobEnd
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: `LocalJob`

`tlm_local`: the task closure is a `LocalJob` of any dispatch `D` whose site is `Site D t`. What a claim leaves is made
from the message in a memory `d0`: any memory with the message's tiles of `D.mem`, as the one at `drain`'s entry.
Every access between two calls is in `jRd` and `jWr`, for each worker. The `tls_index` of `SCRATCH` is `Site.tls`.

A claim has four segments for each tile and one for the entry (`segs`). The boundaries (`Bd`):

| boundary | where |
|---|---|
| `0` | the closure's entry |
| `1 + 4 * j` | tile `j`'s head: the return of `__tls_get_addr` for the first, the claim's return after the last |
| `2 + 4 * j` | the tile's start, `register`'s return included |
| `3 + 4 * j` | the return of `posix_memalign`, or the next tile's head |
| `4 + 4 * j` | the return of `free`, or the next tile's head |

A segment with nothing to do has no step. `Bd` is an inductive proposition: each constructor has the equation of its
index, so no proof computes a boundary from a numeral. `bd_walk_*` has one lemma for each constructor.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- **The tiles' sources in `d0`** are those in `d`. -/
def TCapture.SameMsg (t : TCapture) (d0 d : DataMem) : Prop :=
  ∀ i < t.tiles, ∀ j < t.chunk, t.tileBytes d0 i j = t.tileBytes d i j

/-- The segments of a claim. -/
def segs (c : Claim) : Nat := 4 * (c.stop - c.start) + 1

/-- **The boundary `i` of a claim**, `j` the tile counted from the claim's start. -/
inductive Bd [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop
  /-- The closure's entry. -/
  | start (hi : i = 0) (b : Base D t c m0 c.start tk st) (he : AtEntry D m0 st)
  /-- The return of `__tls_get_addr`. -/
  | first (hi : i = 1) (b : Base D t c m0 c.start tk st) (h15 : At15 k D t c m0 st)
  /-- The tile's head, or the claim's return. -/
  | next (j : Nat) (hi : i = 4 * j + 1) (hb : Nx k D t c m0 (c.start + j) tk st)
  /-- The tile's start. -/
  | tile (j : Nat) (hi : i = 4 * j + 2) (b : Base D t c m0 (c.start + j) tk st) (hu : c.start + j < c.stop)
      (hc : AtCut k D t c m0 c365 (c.start + j) st ∨ AtCut k D t c m0 c98 (c.start + j) st)
  /-- After the request to the allocator. -/
  | asked (j : Nat) (hi : i = 4 * j + 3) (hb : Bd2 k ka kf D t c m0 (c.start + j) tk st)
  /-- After the old block's return. -/
  | grown (j : Nat) (hi : i = 4 * j + 4) (hb : Bd3 k ka kf D t c m0 (c.start + j) tk st)

/-- **Where the segment from the boundary `i` ends**: a stop, the next boundary, or a call of the allocator or of
`register` that returns to it. -/
abbrev SegEnds [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (d0 : DataMem) (c : Claim) (m0 : MachineData)
    (γ : Ghost) (i : Nat) (st s : MachineState) : Prop :=
  D.stop s ∨
    SegPost D True False t.ClaimW (t.ClaimQ d0) segs (Bd k ka kf D t) c m0 i γ st (fun _ => False) s ∨
    FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ) (jWr D True t.ClaimW c m0 γ) s
      (SegPost D True False t.ClaimW (t.ClaimQ d0) segs (Bd k ka kf D t) c m0 i γ st) ∨
    ReallocIn (D.rt.at γ.rt) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
      (jWr D True t.ClaimW c m0 γ) s
      (SegPost D True False t.ClaimW (t.ClaimQ d0) segs (Bd k ka kf D t) c m0 i γ st) ∨
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
      (jWr D True t.ClaimW c m0 γ) D.stop s
      (SegPost D True False t.ClaimW (t.ClaimQ d0) segs (Bd k ka kf D t) c m0 i γ st fun _ => False)

end

public section

variable [Host] {k ka kf kr : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d0 : DataMem} {st : MachineState} {tk : List (BitVec 64 × Nat)}

omit [Host] in
/-- The number of the segments, for `omega`. -/
theorem segs_eq (c : Claim) : segs c = 4 * (c.stop - c.start) + 1 := rfl

/-- **The claim's entry is boundary 0.** -/
theorem bd_start
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hstk : rspOf m0 = D.stk c.worker)
    (hm : ∀ q, Shared t D.job.data q ∨ t.ClaimW c q → m0.dmem.get? q = D.mem.get? q)
    (hl : ∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) :
    Bd k ka kf D t c m0 0 tk ⟨m0, D.job.entry⟩ :=
  .start rfl ⟨hp, hstk, fun q hq => hm q (.inl hq), Nat.le_refl _, fun _ h1 h2 => absurd h1 (Nat.not_le_of_lt h2),
    hp.2.2.2.2.2.2.2.2.2, hl⟩ ⟨rfl, ⟨m0.dmem, rfl⟩, entry_word hp.2.2.2.1⟩

/-- **What other workers do keeps a boundary.** -/
theorem bd_stay (h : Site D t) (hco : ClaimOf D.T D.job.tasks c) {i : Nat} (hb : Bd k ka kf D t c m0 i tk st)
    {M : DataMem} (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = st.data.dmem.get? q) : Bd k ka kf D t c m0 i tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hroom := h.room
  cases hb with
  | start hi b he =>
    obtain ⟨h1, ⟨d, h2⟩, h3⟩ := he
    refine .start hi (b.stay (Nat.le_of_lt hco.1) hm hag) ⟨h1, ⟨M, by rw [h2]⟩, h3.move fun i hi => hag _ (.inl ?_)⟩
    exact LocalJob.scratch_local b.stk hco (ret_stk b.pre.2.2.2.1 (by omega) hi)
  | first hi b h15 =>
    exact .first hi (b.stay (Nat.le_of_lt hco.1) hm hag) (h15.stay b.pre (own_agree h b.pre.2.2.2.1 b.stk hco hag))
  | next j hi hb => exact .next j hi (hb.stay h hco hm hag)
  | tile j hi b hu hc =>
    have ho := own_agree h b.pre.2.2.2.1 b.stk hco hag
    exact .tile j hi (b.stay (Nat.le_of_lt hu) hm hag) hu
      (hc.imp (fun hc => hc.stay movable_c365 b.pre rfl (j := 9) rfl (by decide) ho)
        fun hc => hc.stay movable_c98 b.pre rfl (j := 14) rfl (by decide) ho)
  | asked j hi hb => exact .asked j hi (Bd2.stay hb h hco hm hag)
  | grown j hi hb => exact .grown j hi (Bd3.stay hb h hco hm hag)

/-- **The last boundary is the claim's return.** -/
theorem bd_last (hco : ClaimOf D.T D.job.tasks c) (hb : Bd k ka kf D t c m0 (segs c) tk st) :
    Base D t c m0 c.stop tk st ∧ Returned m0 st := by
  have h1 := hco.1
  have hn := segs_eq c
  cases hb with
  | start hi b he => omega
  | first hi b h15 => omega
  | next j hi hb =>
    have e : c.start + j = c.stop := by omega
    rw [e] at hb
    exact ⟨hb.1, hb.2.elim (fun h => absurd h.1 (Nat.lt_irrefl _)) And.right⟩
  | tile j hi b hu hc => omega
  | asked j hi hb => omega
  | grown j hi hb => omega

/-! ## A segment's run, for each boundary -/

/-- From the closure's entry to the return of `__tls_get_addr`. -/
theorem bd_walk_start (hp : NativeRustcX64.Placed code k) (h : Site D t) {i : Nat} (hi : i = 0)
    (habort : ∀ st, LibAbort st → Host.refuses → D.stop st)
    (w : Here D c γ st.data.dmem) (b : Base D t c m0 c.start (γ.tok c.worker) st) (he : AtEntry D m0 st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have hn : i + 1 ≠ segs c := by
    have h1 := w.claim.1
    have h2 := segs_eq c
    omega
  have next : ∀ s, Base D t c m0 c.start (γ.tok c.worker) s → At15 k D t c m0 s →
      Bd k ka kf D t c m0 (i + 1) (γ.tok c.worker) s := fun s b1 h15 => .first (by omega) b1 h15
  exact (entry_seg hp h w b he not_false hn next).monoR fun s hs => .inr (.inr (.inr (.inr (hs.call habort))))

/-- From the return of `__tls_get_addr` to the first tile's start. -/
theorem bd_walk_first (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (h : Site D t) {i : Nat} (hi : i = 1)
    (habort : ∀ st, LibAbort st → Host.refuses → D.stop st)
    (w : Here D c γ st.data.dmem) (b : Base D t c m0 c.start (γ.tok c.worker) st) (h15 : At15 k D t c m0 st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have hj := w.claim.1
  have hn : i + 1 ≠ segs c := by
    have h2 := segs_eq c
    omega
  have next : ∀ s, Base D t c m0 c.start (γ.tok c.worker) s →
      AtCut k D t c m0 c365 c.start s ∨ AtCut k D t c m0 c98 c.start s →
      Bd k ka kf D t c m0 (i + 1) (γ.tok c.worker) s := fun s b1 hc => .tile 0 (by omega) b1 hj hc
  obtain ⟨line, r⟩ := b.rest w
  have hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0 := by
    obtain ⟨_, ha, _⟩ := h15
    exact ha.word movable_c15
  exact (pro_head hp h b r h15 rfl).bindR fun s1 ⟨⟨_, hA⟩, hk, hs⟩ =>
    (head_seg hkr h hp w b r hj hw not_false hn next rfl hA hk hs).monoR
      fun s hs => hs.elim (fun hs => .inr (.inl hs)) fun hs => .inr (.inr (.inr (.inr (hs.call habort))))

/-- From a tile's head to its start. -/
theorem bd_walk_next (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (h : Site D t) {i j : Nat}
    (habort : ∀ st, LibAbort st → Host.refuses → D.stop st)
    (hi : i = 4 * j + 1) (hlt : i < segs c) (w : Here D c γ st.data.dmem)
    (hb : Nx k D t c m0 (c.start + j) (γ.tok c.worker) st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have h2 := segs_eq c
  have hj : c.start + j < c.stop := by omega
  have hn : i + 1 ≠ segs c := by omega
  have next : ∀ s, Base D t c m0 (c.start + j) (γ.tok c.worker) s →
      AtCut k D t c m0 c365 (c.start + j) s ∨ AtCut k D t c m0 c98 (c.start + j) s →
      Bd k ka kf D t c m0 (i + 1) (γ.tok c.worker) s := fun s b1 hc => .tile j (by omega) b1 hj hc
  obtain ⟨b, ⟨hu, g, ha, hHG⟩ | ⟨hu, -⟩⟩ := hb
  · obtain ⟨line, r⟩ := b.rest w
    exact (head_seg hkr h hp w b r hu (ha.word movable_head) not_false hn next rfl
      (head_at2 b h r hu ha hHG rfl) (fun _ h => h) (fun _ _ => rfl)).monoR
        fun s hs => hs.elim (fun hs => .inr (.inl hs)) fun hs => .inr (.inr (.inr (.inr (hs.call habort))))
  · exact absurd hu (Nat.ne_of_lt hj)

/-- From a tile's start to the answer of the allocator. -/
theorem bd_walk_tile (hp : NativeRustcX64.Placed code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t) {i j : Nat}
    (hi : i = 4 * j + 2) (w : Here D c γ st.data.dmem) (b : Base D t c m0 (c.start + j) (γ.tok c.worker) st)
    (hu : c.start + j < c.stop)
    (hc : AtCut k D t c m0 c365 (c.start + j) st ∨ AtCut k D t c m0 c98 (c.start + j) st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have hn : i + 1 ≠ segs c := by
    have h2 := segs_eq c
    omega
  have next : ∀ tk s, Bd2 k ka kf D t c m0 (c.start + j) tk s → Bd k ka kf D t c m0 (i + 1) tk s := fun tk s h2 =>
    .asked j (by omega) h2
  exact (start_seg hp hka hkf h w b hu hc not_false hn (fun tk s hs => next tk s (.inl hs)) next).monoR fun s hs =>
    hs.imp And.left fun hs => hs.imp_right fun ⟨_, _, hs⟩ => .inr (.inr hs.call)

/-- From the answer of the allocator to the old block's return. -/
theorem bd_walk_asked
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st) {i j : Nat}
    (hi : i = 4 * j + 3) (w : Here D c γ st.data.dmem)
    (hb : Bd2 k ka kf D t c m0 (c.start + j) (γ.tok c.worker) st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have hn : i + 1 ≠ segs c := by
    have h2 := segs_eq c
    omega
  have next : ∀ tk s, Bd3 k ka kf D t c m0 (c.start + j) tk s → Bd k ka kf D t c m0 (i + 1) tk s := fun tk s h3 =>
    .grown j (by omega) h3
  exact (grow_seg hka hkf h hnull w hb not_false hn next).monoR fun s hs => hs.imp_right fun hs => hs.imp_right .inl

/-- From the old block's return to the next tile's head, or the claim's return with its message. -/
theorem bd_walk_grown (hp : NativeRustcX64.Placed code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hd : t.SameMsg d0 D.mem) {i j : Nat} (hi : i = 4 * j + 4) (w : Here D c γ st.data.dmem)
    (hb : Bd3 k ka kf D t c m0 (c.start + j) (γ.tok c.worker) st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  have next : ∀ tk s, Nx k D t c m0 (c.start + j + 1) tk s → Bd k ka kf D t c m0 (i + 1) tk s := fun tk s hx =>
    .next (j + 1) (by omega) hx
  have last : ∀ s, Nx k D t c m0 (c.start + j + 1) (γ.tok c.worker) s → i + 1 = segs c →
      t.ClaimQ d0 c [] s.data.dmem := fun s hx he => by
    have h2 := segs_eq c
    refine ⟨rfl, fun a h1 h3 b hb => ?_⟩
    rw [hd a (Nat.lt_of_lt_of_le h3 (Nat.le_trans w.claim.2.1 h.tasks)) b hb]
    exact hx.1.done a h1 (by omega) b hb
  exact (end_seg hp hka hkf h w hb not_false next last).monoR fun s hs => .inr (.inl hs)

/-- **A segment's run** from each boundary, in the claim's footprint. -/
theorem bd_walk (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st)
    (hd : t.SameMsg d0 D.mem) {i : Nat} (hi : i < segs c) (w : Here D c γ st.data.dmem)
    (hb : Bd k ka kf D t c m0 i (γ.tok c.worker) st) :
    Eventually (jConf D t c m0 γ).tr (SegEnds k ka kf D t d0 c m0 γ i st) st := by
  cases hb with
  | start he b h0 => exact bd_walk_start hp h he (fun _ h hr => hnull _ (.inr ⟨h, hr⟩)) w b h0
  | first he b h15 => exact bd_walk_first hp hkr h he (fun _ h hr => hnull _ (.inr ⟨h, hr⟩)) w b h15
  | next j he hb => exact bd_walk_next hp hkr h (fun _ h hr => hnull _ (.inr ⟨h, hr⟩)) he hi w hb
  | tile j he b hu hc => exact bd_walk_tile hp hka hkf h he w b hu hc
  | asked j he hb => exact bd_walk_asked hka hkf h (fun _ h => hnull _ (.inl h)) he w hb
  | grown j he hb => exact bd_walk_grown hp hka hkf h hd he w hb

/-- A byte apart from the GOT's slots is in none of them. -/
theorem got_ne {q : BitVec 64} (hq : GotApart q 1) {l : Label} (hl : l ∈ slotSyms) (h : InRange (gotAddr l) 8 q) :
    False := by
  have hsub : ∀ l ∈ slotSyms, l ∈ runtimeSyms := by decide
  refine hq l (hsub l hl) (q - gotAddr l).toNat h ?_
  rw [BarFix.at_off]
  exact BarFix.self _

/-- **`transpose_lane_major`'s task closure is a `LocalJob`** of the dispatch `D`. Its stops are those of a failed call of
the allocator (`hnull`), and of a tile that is too large (`Site.stop`). -/
theorem tlm_local (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st) (hd : t.SameMsg d0 D.mem) :
    LocalJob D True False (fun _ => Shared t D.job.data) t.ClaimW (t.ClaimQ d0) segs (Bd k ka kf D t) where
  pos _ := Nat.succ_pos _
  apart c c' hc hc' ha q hq := by
    obtain ⟨h1, h2⟩ := TCapture.claim_apart (T := D.T) h.geom h.nw h.apart
      ⟨hc.1, Nat.le_trans hc.2.1 h.tasks, hc.2.2⟩ ⟨hc'.1, Nat.le_trans hc'.2.1 h.tasks, hc'.2.2⟩ ha hq
    exact ⟨h1, fun hs => hs.elim h2 fun ⟨_, hs, hl⟩ => got_ne (h.off q (.inr (h.out hc hq))) hs hl⟩
  bytes _ q hc hq := h.bytes q (hq.imp_right (h.out hc))
  fixed _ q hc hq := h.fixed q (h.out hc hq)
  frame _ _ _ _ _ hQ hd := hQ.frame fun q hq => hd q (.inr (.inl hq))
  start _ _ _ _ hpre hstk _ hm _ hl := bd_start hpre hstk hm hl
  stable _ _ _ _ _ _ hc hb hm _ hag := bd_stay h hc hb hm hag
  walk _ _ _ _ _ hc hi hb hg _ hpl hh hf _ _ _ := bd_walk hp hkr hka hkf h hnull hd hi ⟨hc, hg, hpl, hh, hf⟩ hb
  done _ _ _ _ hc hb := by
    obtain ⟨b, h1, h2, h3⟩ := bd_last hc hb
    exact ⟨h1, h2, h3, b.df, b.line⟩

end

#guard_axioms tlm_local

end ProverX64V3Clmul.Ntt.Transpose
