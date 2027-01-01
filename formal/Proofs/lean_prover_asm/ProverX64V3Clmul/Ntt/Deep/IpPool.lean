module

public import ProverX64V3Clmul.Ntt.Deep.IpCall
public import ProverX64V3Clmul.Ntt.Deep.IpSeg1
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: the premises of `codeSteps_of_sink`

- `ip_own_ends`: the claim's own segments, with the names of the calls that end them. `ip_own`, `ip_walk`: the same, as
  the pool takes them.
- `ip_frame`: what the sink's call leaves of the claim's state and of what holds between two moves.
- `ipTrampOk`: `TrampOk` for the deferred closure, from the site (`IpAt`), the places of the sink's bytes (`JobPlace`)
  and the sink's contract (`HoSinkRep`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep)
open ProverX64V3Clmul.Ntt.GatheredRun (toRun lineTok_pos)

set_option Elab.async false

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c c' : Claim} {m0 m1 : MachineData} {γ γ' : Ghost} {M M' : DataMem}
  {st : MachineState} {i e : Nat} {s s' : DataMem × (Claim → Loc)}

/-- **The ends of the own segment `e`**, whose calls are named: a boundary, `free`, a function that allocates nothing,
or `posix_memalign` for at most `askMost x` bytes, which only segment 2 calls. A boundary with no call follows no failed
allocation (`Refused`). -/
@[expose] def OwnEnds (rt : Runtime) (tb : BitVec 64) (x : IpArgs) (m0 : MachineData) (e : Nat)
    (rd wr : BitVec 64 → Prop) (st : MachineState) (G : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  (G (fun _ => False) st ∧ (e = 2 → ¬ Refused m0 st)) ∨ (e ≠ 2 ∧ FreeIn rt rd wr st G) ∨
    (e ≠ 2 ∧ QuietIn rt tb rd wr st (G fun _ => False)) ∨
      ∃ n ≤ askMost x, AlignedIn rt 6 n rd wr st (G fun _ => False)

/-- The ends of an own segment, for a stronger statement about them. -/
theorem OwnEnds.mono {rt : Runtime} {tb : BitVec 64} {rd wr : BitVec 64 → Prop} {st : MachineState}
    {G G' : (BitVec 64 → Prop) → MachineState → Prop} (hG : ∀ fr st', G fr st' → G' fr st')
    (h : OwnEnds rt tb x m0 e rd wr st G) : OwnEnds rt tb x m0 e rd wr st G' := by
  rcases h with ⟨h, h'⟩ | ⟨h', S, σ, k, hb, h1, h2, h3, h4, h5⟩ | ⟨h', h⟩ | ⟨n, hn, h⟩
  · exact .inl ⟨hG _ _ h, h'⟩
  · exact .inr (.inl ⟨h', S, σ, k, hb, h1, h2, h3, h4, fun st' h => hG _ _ (h5 st' h)⟩)
  · exact .inr (.inr (.inl ⟨h', h.mono fun _ h => hG _ _ h⟩))
  · exact .inr (.inr (.inr ⟨n, hn, h.mono fun _ h => hG _ _ h⟩))

/-- **The own segments**, each to the next position, or to the call of the runtime that ends it. The only stops are the
lines' overflow and a failed allocation. -/
theorem ip_own_ends (J : JobPlace D P) (r : HoSinkRep D P) (o : IpAt D x k ka kf kr N0 P Bad)
    (hcl : ClaimOf D.T D.job.tasks c) (hi : (i < c.stop ∧ e < 5) ∨ (i = c.stop ∧ e < 1))
    (hR : poolRep D P (ipTramp D x k ka kf P) Q st.data.dmem γ s)
    (hO : IpBd k ka kf D x i c m0 e (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun st₁ =>
      (D.stop st₁ ∧ ((e = 2 ∧ 2 ^ 55 ≤ x.need) ∨ (e = 3 ∧ Refused m0 st))) ∨
      OwnEnds (D.rt.at γ.rt) (D.tbs c.worker) x m0 e (Rd0 D x c m0 γ) (Wr0 D c m0 γ) st₁
        (fun fr st' => OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st')) st := by
  have hG := r.ghost _ _ _ hR.1
  have g : IpGlob D x P st.data.dmem γ := hR.2.2.2
  have C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem := ⟨o, hcl, hO.1, g, hG⟩
  obtain ⟨hp, hlo, hdf, h⟩ := hO
  have hrsp := hp.stk
  have own : ∀ {e : Nat}, i < c.stop → e + 1 < 5 → ∀ fr st', Post0 D (IpBd k ka kf D x i) c m0 e γ st fr st' →
      OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st' := fun hi he _ _ h =>
    own_of_post o hG g hcl hrsp hi he h
  rcases e with _ | _ | _ | _ | _ | e
  · rcases h with ⟨rfl, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, line, len, h6, h7⟩
    · exact (seg0_enter C h1 h2 hdf h3 h4).monoR fun s1 h =>
        .inr (OwnEnds.mono (own hcl.1 (by decide)) (.inr (.inr (.inl ⟨by decide, h⟩))))
    · have hle : i ≤ c.stop := hi.elim (fun h => Nat.le_of_lt h.1) fun h => Nat.le_of_eq h.1
      refine (seg0_back C h1 hle h2 h3 hdf h4 h5 h6 h7).monoR fun s1 h =>
        .inr (.inl ⟨?_, fun e => absurd e (by decide)⟩)
      rcases h with ⟨hi, h⟩ | ⟨hi, h⟩
      · exact own hi (by decide) _ _ h
      · refine next_of_post o hG g hcl hrsp h fun γ' hB _ _ => ?_
        have hN : nextPos (ipTramp D x k ka kf P).np (ipTramp D x k ka kf P).ne (fun c i ↦ (P.segs c i).length) c
            (.own i 0) = none := by
          show (if i < c.stop then (if 0 + 1 < 5 then some (SinkPos.own i (0 + 1)) else some (.call i 0))
            else if 0 + 1 < 1 then some (.own i (0 + 1)) else none) = _
          rw [ite_eq_right (show ¬ i < c.stop by omega)]
          rfl
        rw [hN]
        exact hB
  · obtain ⟨hi, h⟩ := h
    exact (seg1 C hlo hi hdf h).monoR fun s1 h => .inr (OwnEnds.mono (own hi (by decide))
      (h.imp (fun h => ⟨h, fun e => absurd e (by decide)⟩) fun h => .inr (.inl ⟨by decide, h⟩)))
  · obtain ⟨hi, h⟩ := h
    exact (seg2 C hlo hi hdf h).monoR fun s1 h => h.imp (And.imp_right fun h => .inl ⟨rfl, h⟩) fun h =>
      OwnEnds.mono (own hi (by decide)) (h.imp (And.imp_right fun h _ => h) fun h => .inr (.inr h))
  · obtain ⟨hi, h⟩ := h
    exact (seg3 C hlo hi h).monoR fun s1 h => h.imp (And.imp_right fun h => .inr ⟨rfl, h⟩) fun h =>
      OwnEnds.mono (own hi (by decide)) (h.imp (fun h => ⟨h, fun e => absurd e (by decide)⟩) fun h =>
        .inl ⟨by decide, h⟩)
  · obtain ⟨hi, h⟩ := h
    exact (seg4 J r C hR hlo hi h).monoR fun s1 h => .inr (.inl ⟨h, fun e => absurd e (by decide)⟩)
  · exact h.elim

/-- The same, with the runtime's calls as a claim on the pool takes them. -/
theorem ip_own (J : JobPlace D P) (r : HoSinkRep D P) (o : IpAt D x k ka kf kr N0 P Bad)
    (hcl : ClaimOf D.T D.job.tasks c) (hi : (i < c.stop ∧ e < 5) ∨ (i = c.stop ∧ e < 1))
    (hR : poolRep D P (ipTramp D x k ka kf P) Q st.data.dmem γ s)
    (hO : IpBd k ka kf D x i c m0 e (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun st₁ => D.stop st₁ ∨
      OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s (fun _ => False) none st₁ ∨
      FreeIn (D.rt.at γ.rt) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) st₁
        (fun fr st' => OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st') ∨
      ReallocIn (D.rt.at γ.rt) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) st₁
        (fun fr st' => OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st') ∨
      RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) st₁
        (OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s (fun _ => False) none)) st := by
  refine (ip_own_ends J r o hcl hi hR hO).monoR fun s1 h => h.imp And.left fun h => ?_
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨n, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h.call))
  · exact .inr (.inr (.inr h.call))

/-- **The own segments.** -/
theorem ip_walk (J : JobPlace D P) (r : HoSinkRep D P) (o : IpAt D x k ka kf kr N0 P Bad)
    (hcl : ClaimOf D.T D.job.tasks c) (hi : (i < c.stop ∧ e < 5) ∨ (i = c.stop ∧ e < 1))
    (hR : poolRep D P (ipTramp D x k ka kf P) Q st.data.dmem γ s) (hO : IpBd k ka kf D x i c m0 e (γ.tok c.worker) st)
    {held Sh oR oW : BitVec 64 → Prop} :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) (fun st₁ => D.stop st₁ ∨
      SegEnd Host.exe (D.rt.at γ.rt) (D.tbs c.worker) none (Rd0 D x c m0 γ) (Wr0 D c m0 γ) oR oW held Sh st₁
        (OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s)) st := by
  refine (ip_own J r o hcl hi hR hO).monoR fun s1 h => h.imp id fun h => LocalJob.segEnd_of
    (G := fun fr st' => OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st') (fun _ _ h => h) h

/-- **After a segment of the sink's call.** -/
theorem ip_frame (J : JobPlace D P) (r : HoSinkRep D P) (o : IpAt D x k ka kf kr N0 P Bad)
    (hcl : ClaimOf D.T D.job.tasks c) (hR : poolRep D P (ipTramp D x k ka kf P) Q M γ s)
    (hF : IpFrm k D x c m0 i m1 (γ.tok c.worker) M) (hG' : GhostOk D.rt D.T γ' M')
    (hg : GhostStep c.worker γ γ' M M') (htok : γ'.tok = γ.tok) (hgone : ∀ q, γ'.gone q → γ.gone q)
    (hhole : ∀ p, InHole p → (M.get? p).isNone → (M'.get? p).isNone)
    (hsame : SameOutside M M' fun q => JobByte P.J P.H M q ∨ scratchRet m1 P.S q ∨ γ.rt.own q ∨ (M.get? q).isNone) :
    IpGlob D x P M' γ' ∧ IpFrm k D x c m0 i m1 (γ'.tok c.worker) M' ∧
      ∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ' M' w := by
  have E := o.entryOk
  have g : IpGlob D x P M γ := hR.2.2.2
  have hG := r.ghost _ _ _ hR.1
  have hw := hcl.2.2
  have h0 := hF.pre.stack
  have hroom := o.roomSink
  have hsp : rspOf m1 = rspOf m0 - BitVec.ofNat 64 160 := hF.rsp.trans (fr_zero m0)
  have hstk : ∀ q, scratchRet m1 P.S q → D.Local q := fun q hq =>
    LocalJob.scratch_local hF.pre.stk hcl (callee_stk h0.1 h0.2.1 hsp hroom hq)
  -- a byte that the call leaves
  have heq : ∀ q, (M.get? q).isSome → ¬ γ.rt.own q → ¬ JobByte P.J P.H M q → ¬ scratchRet m1 P.S q →
      M'.get? q = M.get? q := fun q h1 h2 h3 h4 => hsame q fun h => h.elim h3 fun h => h.elim h4 fun h =>
    h.elim h2 (not_none h1)
  have cell : ∀ v < D.T, ∀ q, InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q → M'.get? q = M.get? q :=
    fun v hv q hq => by
      obtain ⟨a1, a2, -⟩ := g.pool.plain (E.cell_src hv hq) (E.cell_mapped hv hq)
      exact heq q a1 a2 (fun h => (ip_byte J o r hR h).2.1 v hv hq) fun h => E.cell_loc hv hq (hstk q h)
  have mine : ∀ q, Mine D c (γ.tok c.worker) q → M'.get? q = M.get? q := fun q hq => by
    obtain ⟨a1, a2, -, -, -, a6⟩ := o.mine g hG hw hq
    exact heq q a1 a2 (job_mine J o r hR hw hq) fun h => a6 (hstk q h)
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, g.pool.step hG hG' hw hg htok hgone hhole, fun q hq => ?_⟩, ?_,
    fun v hv _ ⟨line, h1, h2⟩ => ?_⟩
  · obtain ⟨⟨a1, a2, -⟩, a3, -⟩ := o.shared g hq
    exact (heq q a1 a2 (job_shared o r hR.1 hq) fun h => a3 (hstk q h)).trans (g.words q hq)
  · refine hg.1 q ?_ (g.loc q hq)
    rintro (h | h)
    · exact E.loc_src hq (g.pool.since.own q h)
    · exact E.loc_src hq (g.pool.tok _ hw q h)
  · refine (hsame q ?_).trans (g.same q hq)
    rintro ((h | ⟨b, hb, hin⟩) | h | h | h)
    · exact hq (.inr (.inr (.inl h)))
    · exact (r.heap M γ s hR.1 b hb).elim (fun hb => hq (.inr (.inr (.inr (.inr (.inl ⟨b, hb, hin⟩)))))) fun hf =>
        hq (.inr (.inr (.inr (.inl (hf q hin)))))
    · exact hq (.inl (hstk q h))
    · exact hq (.inr (.inl (g.pool.since.own q h)))
    · exact hq (.inr (.inl (g.pool.back h)))
  · rw [htok]
    refine hF.move (fun o' h8 ho => ?_) mine
    have hl := LocalJob.scratch_local hF.pre.stk hcl (fr_stk h0 (by omega) ho)
    obtain ⟨a1, a2, -⟩ := g.pool.plain (E.loc_src hl) (E.loc _ hl).2
    refine heq _ a1 a2 (fun h => (ip_byte J o r hR h).1.1 hl) fun h => ?_
    unfold scratchRet at h
    rw [hF.rsp] at h
    exact fr_off_low h0 hroom h8 ho h
  · have h2' : γ'.tok v = lineTok line := by rw [htok]; exact h2
    exact ⟨line, LocalJob.scratchAt_congr h1 (cell v hv) (LocalJob.mapped_line (γ := γ') (w := v) h2' fun b hb =>
      (hG'.1.2.1.2.2 b (hG'.2.1 v hv b hb)).1), h2'⟩

/-- RSP and RDX of the call's record. -/
theorem ip_ent {l : List (BitVec 64 × Nat)} : rspOf ((ipTramp D x k ka kf P).Ent c m0 i l) = fr m0 0 ∧
    reg ((ipTramp D x k ka kf P).Ent c m0 i l) .rdx = (l.headD (0, 0)).1 := by
  constructor
  · show ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx (l.headD (0, 0)).1).get64 .rsp = fr m0 0
    exact (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
  · show ((m0.regs.set64 .rsp (fr m0 0)).set64 .rdx (l.headD (0, 0)).1).get64 .rdx = (l.headD (0, 0)).1
    exact get64_set64_self _ _ _

/-- **The rows of a call are in the worker's hands.** -/
theorem ip_rows (o : IpAt D x k ka kf kr N0 P Bad) (hcl : ClaimOf D.T D.job.tasks c)
    (hF : IpFrm k D x c m0 i m1 (γ.tok c.worker) M) {q : BitVec 64} (hq : RowAt P i m1 q) :
    InWords (γ.tok c.worker) q := by
  obtain ⟨line, len, h1, h2, h3, h4⟩ := hF.scr
  have hlt : i < D.job.tasks := Nat.lt_of_lt_of_le hF.hi hcl.2.1
  have hq : InRange (reg m1 .rdx) (8 * (P.blk (P.first + i * 2 ^ P.k)).length) q := hq
  rw [o.blk i hlt, length_deepRows, ← x.chunk_eq, h4] at hq
  exact Cx.rows_tok h2 h3 h1.2.2.2.1.2 hq

/-- **`TrampOk` for `DeepPass::in_place`'s closure**, for a deferred task. -/
theorem ipTrampOk {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
    {Same : DataMem → DataMem → Prop} (J : JobPlace D P) (o : IpAt D x k ka kf kr N0 P Bad) (r : HoSinkRep D P)
    (hlen : ∀ c i, 0 < (P.segs c i).length) (hwords : ∀ d, AlignedWords (P.L d)) :
    TrampOk D P (ipTramp D x k ka kf P) Q Bad steps l0 Same (SinkEnd D P steps l0 Same) := by
  have E := o.entryOk
  have hN : 288 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) o.roomRt
  have glob : ∀ {M γ s}, poolRep D P (ipTramp D x k ka kf P) Q M γ s → IpGlob D x P M γ := fun h => h.2.2.2
  have gh : ∀ {M γ s}, poolRep D P (ipTramp D x k ka kf P) Q M γ s → GhostOk D.rt D.T γ M := fun h =>
    r.ghost _ _ _ h.1
  have stkLoc : ∀ {c m0 q}, rspOf m0 = D.stk c.worker → ClaimOf D.T D.job.tasks c → scratchRet m0 D.S q → D.Local q :=
    fun h1 h2 h3 => LocalJob.scratch_local h1 h2 h3
  -- the shared part of a claim's writes
  have wr : ∀ {c m0 γ q}, rspOf m0 = D.stk c.worker → ClaimOf D.T D.job.tasks c → Wr0 D c m0 γ q → ¬ D.Local q →
      Mine D c (γ.tok c.worker) q := fun h1 h2 h3 h4 => (wr_own h3).resolve_left fun h => h4 (stkLoc h1 h2 h)
  have idLoc : ∀ {c q}, ClaimOf D.T D.job.tasks c → D.idsOk → InRange (D.idAt c.worker) 8 q → D.Local q :=
    fun h1 h2 h3 => .inr (.inl (.inr ⟨h2, _, h1.2.2, h3⟩))
  exact
    { np_pos := fun _ _ => Nat.succ_pos _
      ne_pos := fun _ => Nat.one_pos
      len_pos := hlen
      stop := o.stop
      words := hwords
      reads := r.reads
      loc := fun M γ s q hR hq => (glob hR).loc q hq
      job := fun M γ s q hR hq => (ip_byte J o r hR hq).1
      fix := fun M γ s q hR hq => (ip_byte J o r hR hq).2.2
      got := fun M γ s q hR hq => o.got_slot (glob hR) hq
      stk := fun M γ s w q hR hw hq => o.stk (glob hR) hw hq
      ent := fun c m0 i l q hcl hrsp hq => by
        have hroom := o.room _ hcl.2.2
        rw [← hrsp] at hroom
        exact LocalJob.scratch_stk hrsp (callee_stk hroom.1 hroom.2 (ip_ent.1.trans (fr_zero m0)) o.roomSink hq)
      fresh := fun M γ s hR => J.fresh (glob hR).pool
      rows := fun M γ s c m0 i m1 q hR hcl hF _ hq => by
        have ht := ip_rows o hcl (show IpFrm k D x c m0 i m1 (γ.tok c.worker) M from hF) hq
        obtain ⟨a1, a2, a3, a4, -, a6⟩ := o.mine (glob hR) (gh hR) hcl.2.2 (.inr ht)
        exact ⟨a1, a2, a3, a4, a6, fun _ => ht⟩
      ownFoot := fun c m0 i e γ st s q hcl hrsp hR _ hq => by
        have g := glob hR
        have hw : Wr0 D c m0 γ q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
            (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ ¬ D.Fixed q := fun hq => by
          rcases wr_own hq with hq | hq
          · have hs := LocalJob.scratch_stk hrsp hq
            obtain ⟨b1, b2, b3, b4, b5, -⟩ := o.stk g hcl.2.2 hs
            exact ⟨b2, b3, b4, b5, fun _ => .inl hs, b1⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o.mine g (gh hR) hcl.2.2 hq
            exact ⟨a1, a2, a3, a4, fun h => absurd h a6, a5⟩
        have fin : ∀ q, (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
            (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) → (Wr0 D c m0 γ q → ¬ D.Fixed q) →
            (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
              (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (Wr0 D c m0 γ q → ¬ D.Fixed q) :=
          fun q ⟨h1, h2, h3, h4, h5⟩ h6 => ⟨h1, h2, h3, h4, h5, h6⟩
        have hfix : Wr0 D c m0 γ q → ¬ D.Fixed q := fun h => (hw h).2.2.2.2.2
        have hall : Wr0 D c m0 γ q → _ := fun h => fin q ⟨(hw h).1, (hw h).2.1, (hw h).2.2.1, (hw h).2.2.2.1,
          (hw h).2.2.2.2.1⟩ hfix
        rcases (show Rd0 D x c m0 γ q ∨ Wr0 D c m0 γ q from hq) with (hq | ⟨h1, h2⟩ | hq) | hq
        · obtain ⟨⟨a1, a2, a3, a4, -⟩, a5, -⟩ := o.shared g hq
          exact fin q ⟨a1, a2, a3, a4, fun h => absurd h a5⟩ hfix
        · have hl := idLoc hcl h1 h2
          obtain ⟨a1, a2, a3, -⟩ := g.pool.plain (E.loc_src hl) (E.loc q hl).2
          exact fin q ⟨a1, a2, a3, fun h => (E.bar q h).2.1 (.inr ⟨h1, _, hcl.2.2, h2⟩), fun _ => .inr h2⟩ hfix
        · exact hall hq
        · exact hall hq
      ownJob := fun c m0 i e γ st s q hcl hR hO hq hj => by
        have hrsp := (show IpBd k ka kf D x i c m0 e (γ.tok c.worker) st from hO).1.stk
        have hnl := (ip_byte J o r hR hj).1.1
        have hw : ¬ Wr0 D c m0 γ q := fun h => job_mine J o r hR hcl.2.2 (wr hrsp hcl h hnl) hj
        rcases (show Rd0 D x c m0 γ q ∨ Wr0 D c m0 γ q from hq) with (hq | ⟨h1, h2⟩ | hq) | hq
        · exact job_shared o r hR.1 hq hj
        · exact hnl (idLoc hcl h1 h2)
        · exact hw hq
        · exact hw hq
      ownFresh := fun c m0 i e γ st s q hcl _ hO hw hl hf => by
        have hrsp := (show IpBd k ka kf D x i c m0 e (γ.tok c.worker) st from hO).1.stk
        exact (wr hrsp hcl hw hl).resolve_left fun h => o.cellFresh _ hcl.2.2 q h hf
      excl := fun c c' m0 m0' i i' e e' γ st st' s q hcc hcl hcl' hR hO hO' hw hl => by
        have g := glob hR
        have hm := wr (show IpBd k ka kf D x i c m0 e (γ.tok c.worker) st from hO).1.stk hcl hw hl
        have hrsp' := (show IpBd k ka kf D x i' c' m0' e' (γ.tok c'.worker) st' from hO').1.stk
        have hnw : ¬ Wr0 D c' m0' γ q := fun h =>
          o.mine_apart g (gh hR) hcl.2.2 hcl'.2.2 hcc.1 hm (wr hrsp' hcl' h hl)
        refine ⟨fun h => ?_, hnw⟩
        rcases (show Rd0 D x c' m0' γ q from h) with h | ⟨h1, h2⟩ | h
        · obtain ⟨⟨-, -, -, -, a5⟩, -⟩ := o.shared g h
          exact hm.elim ((o.use h).2.2.2 _ hcl.2.2) (a5 _ hcl.2.2)
        · exact hl (idLoc hcl' h1 h2)
        · exact hnw h
      need := fun c c' M γ s q hcl _ hR hl hn => by
        have g := glob hR
        have key : c.worker ≠ c'.worker ∧ ClaimOf D.T D.job.tasks c' ∧ Mine D c' (γ.tok c'.worker) q := by
          rcases hn with ⟨hne, m0, e, p, on, st, hp, hat, hv, hq⟩ | h | h
          · refine ⟨hne, hat.1, ?_⟩
            cases p with
            | own i k => exact hq
            | call i b =>
              refine hq.elim (fun hq => ?_) id
              obtain ⟨m1, -, hE, hF, -⟩ := hat.pos hp
              refine .inr (ip_rows o hat.1 (show IpFrm k D x c' m0 i m1 (γ.tok c'.worker) st.data.dmem from hF) ?_)
              unfold RowAt at hq ⊢
              rw [hE.2]
              exact hq
          · exact h.elim
          · exact h
        obtain ⟨hne, hcl', hm⟩ := key
        obtain ⟨a1, a2, -⟩ := o.mine g (gh hR) hcl'.2.2 hm
        have hnm := o.mine_apart g (gh hR) hcl'.2.2 hcl.2.2 (Ne.symm hne) hm
        exact ⟨a1, a2, fun h => hnm (.inr h), job_mine J o r hR hcl'.2.2 hm, fun m0 i e st _ hO hw =>
          hnm (wr (show IpBd k ka kf D x i c m0 e (γ.tok c.worker) st from hO).1.stk hcl hw hl)⟩
      start := fun c m0 γ s _ _ hpre hrsp _ _ hrest _ => by
        obtain ⟨p1, p2, p3, p4, p5, -, -, -, -, p6⟩ := hpre
        exact (show IpBd k ka kf D x c.start c m0 0 (γ.tok c.worker) ⟨m0, D.job.entry⟩ from
          ⟨⟨p1.trans o.data, p2, p3, p4, p5, hrsp⟩, Nat.le_refl _, p6, .inl ⟨rfl, rfl, fun _ => rfl,
            ⟨fun _ hw => absurd hw List.not_mem_nil, fun _ _ => rfl⟩, hrest⟩⟩)
      walk := fun c m0 i e γ st s held Sh oR oW hcl _ hpos hR _ hO => ip_walk J r o hcl hpos.2 hR hO
      back := fun c m0 i m1 γ st s _ _ _ _ _ _ hF hpc hsp hs hdf => by
        have hF : IpFrm k D x c m0 i m1 (γ.tok c.worker) st.data.dmem := hF
        obtain ⟨line, len, h1, h2, -⟩ := hF.scr
        exact (show IpBd k ka kf D x (i + 1) c m0 0 (γ.tok c.worker) st from
          ⟨hF.pre, Nat.le_succ_of_le hF.lo, hdf, .inr ⟨Nat.lt_succ_of_le hF.lo, hpc.trans hF.back, by
            rw [hsp, hF.rsp]
            exact fr_add m0 0 8, by
            rw [Nat.add_sub_cancel]
            exact (hs.1 .r15 rfl).trans hF.r15, hF.frame, line, len, h1, h2⟩⟩)
      fin := fun c m0 γ st s _ _ _ hF => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := (show IpFin D c m0 (γ.tok c.worker) st from hF)
        exact ⟨⟨h1, h2, h3, h4, h5⟩, trivial⟩
      pool := fun M M' γ s hR hv => by
        have hsome := view_isSome hv fun q hq => (glob hR).loc q hq
        obtain ⟨h1, h2, h3⟩ := (glob hR).view_move o (gh hR) (fun q hq => (hv q).1 hq) hsome
        exact ⟨h2, h1, h3⟩
      frame := fun c m0 i m1 γ γ' M M' s s' hcl _ hR _ hF hRep _ hg htok hgone hhole hsame _ =>
        ip_frame J r o hcl hR hF (r.ghost _ _ _ hRep) hg htok hgone hhole hsame
      stableO := fun c c' m0 i e γ γ' st s s' M' hcl _ hcc _ hO _ hg heq => by
        have hO : IpBd k ka kf D x i c m0 e (γ.tok c.worker) st := hO
        show IpBd k ka kf D x i c m0 e (γ'.tok c.worker) _
        rw [hg.2.1 _ hcc.1]
        exact hO.move hN (fun q hq => heq q (.inl (stkLoc hO.1.stk hcl hq))) fun q hq => heq q (.inr hq)
      stableF := fun c c' m0 i m1 γ γ' M s s' M' hcl _ hcc _ hF _ hg heq => by
        have hF : IpFrm k D x c m0 i m1 (γ.tok c.worker) M := hF
        show IpFrm k D x c m0 i m1 (γ'.tok c.worker) M'
        rw [hg.2.1 _ hcc.1]
        exact hF.move (fun o' _ ho => heq _ (.inl (stkLoc hF.pre.stk hcl (fr_stk hF.pre.stack (by omega) ho))))
          fun q hq => heq q (.inr (.inr hq))
      stableE := fun c c' m0 γ γ' st s s' M' _ _ hcc _ hF _ hg heq => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := (show IpFin D c m0 (γ.tok c.worker) st from hF)
        show IpFin D c m0 (γ'.tok c.worker) _
        rw [hg.2.1 _ hcc.1]
        exact ⟨h1, h2, h3, h4, h5.move fun q hq => heq q (.inr (.inr hq))⟩
      leftView := fun _ _ _ _ _ _ _ _ => trivial
      leftStable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
      init := ⟨(J.init E).1, (J.init E).2, (show IpGlob D x P D.mem (entGhost D) from
        { words := fun _ _ => rfl
          loc := fun q hq => (E.loc q hq).2
          pool := PoolSince.refl D
          same := fun _ _ => rfl })⟩
      final := fun M γ s cs hR hd hknown hold hrest hid ht _ _ hran => ⟨cs, s,
        { tiles := ht
          ran := hran
          model := hd
          heap := fun x hx => ⟨hR.2.1 x hx, r.heap M γ s hR.1 x hx⟩
          old := hold
          known := hknown
          since := (glob hR).pool
          ghost := gh hR
          rest := hrest
          ids := hid
          same := (glob hR).same }⟩ }

end

end

#guard_axioms ip_walk
#guard_axioms ipTrampOk

end ProverX64V3Clmul.Ntt.Deep
