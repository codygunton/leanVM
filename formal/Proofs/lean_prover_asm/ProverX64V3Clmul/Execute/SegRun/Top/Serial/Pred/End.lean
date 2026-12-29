module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.EndCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ends
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Qual
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Checks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.EndCuts

/-!
# `segments::run`'s serial part (x86-64): from `predict`'s end to `Checks 3`

`AtE` (989): iteration 1's cursors are dropped (`pe_step`), the `Prediction` is put together (`sq_step`) and qualified
(`sv_step`): `Checks 3` (1123), or the prediction is dropped and the loop's head comes next (`Quit`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Trace (add_apply eval_load)

@[expose] public section

/-- The own blocks from `predict`'s end on: the prediction's three `Vec`s and `frame1`. -/
def endOwn (X : PredX) (g : Nat → BitVec 64) : List Region :=
  (⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8 ++ (⟨g 150, g 151⟩ : VecHdr).block 48 ++
    [(g 90, 32 * X.f1.length)]

/-- **The prediction built**, at the template `A`. -/
structure AtQ [Host] (c : Ctx) (X : PredX) (A : Cut2) (a : List Arg) (σ : RtState) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  held : PHeld c X.it X.u (c.es0 ++ X.es') X.bl (endOwn X g) X.tb σ A g st
  fin : EndD c X a g st.data.dmem

/-- The end's ghosts but `frame1`'s length. -/
def enGh : List Nat := [47, 51, 57, 58, 61, 62, 64, 65, 90, 101, 105, 106, 108, 109, 132, 140, 141, 146, 150, 151, 152]

/-- An edge of the end: the template, the ranges, the ghosts `gh` kept. -/
def enOk (gh : List Nat) (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (sg A B S) A B 13 S limA && (A.dirty ++ limA).all (covered (sg A B S) [] A B) &&
    gh.all fun j ↦ decide (sv (sg A B S) j = .var j)

/-- The pc's and the stream's words. -/
structure PS [Kraken.Labels] (c : Ctx) (X : PredX) (g : Nat → BitVec 64) : Prop where
  pc : (g 222).toNat % 2 ^ 32 = X.y.2.1.pc
  ms : (g 223).toNat % 2 ^ 32 = X.ms

/-- The `Prediction`'s 4-byte words. -/
structure PW [Kraken.Labels] (c : Ctx) (X : PredX) (g : Nat → BitVec 64) : Prop extends PS c X g where
  fp : (g 220).toNat % 2 ^ 32 = X.u.2.1.fp
  nf : (g 221).toNat % 2 ^ 32 = X.u.2.1.nextFree
  stride : (g 224).toNat % 2 ^ 32 = X.f1.length
  dnf : (g 225).toNat % 2 ^ 32 = X.u.2.1.nextFree - X.t.2.1.nextFree

end

set_option Elab.async false

public section

/-! ## The decided checks -/

theorem pe_ok : callOk2 [] [] [] pe' sf 13 wEPe.S0 limA [] [] = true ∧
    (pe'.dirty ++ limA).all (covered [] [] pe' sf) = true ∧ enOk (102 :: enGh) pe' sq wEPe.S1 = true ∧
    enOk (102 :: enGh) sf sq wESf.S0 = true ∧ wEPe.S0.reg .rsp = some (.ptr 0 0) ∧ wEPe.S0.reg .rdi = some (.var 65) := by
  decide +kernel

/-- The drop's edge by the leaf `S`. -/
@[expose] def drOk (S : SState) : Bool :=
  enOk [] sv' dr0 S && decide (sv (sg sv' dr0 S) 207 = .var 108 ∧ sv (sg sv' dr0 S) 208 = .var 109 ∧
    sv (sg sv' dr0 S) 211 = .var 141 ∧ sv (sg sv' dr0 S) 212 = .var 140 ∧ sv (sg sv' dr0 S) 214 = .var 150 ∧
    sv (sg sv' dr0 S) 215 = .var 151 ∧ sv (sg sv' dr0 S) 205 = .var 101 ∧ sv (sg sv' dr0 S) 206 = .var 90)

theorem dr_oks : drOk wESv.S0 = true ∧ drOk wESv.S1 = true ∧ drOk wESv.S2 = true ∧ drOk wESv.S3 = true := by
  decide +kernel

/-- The ghosts from the drop's end to the loop's head. -/
@[expose] def agS : List (Nat × Sym) := [(101, .var 205), (90, .var 206)]

theorem ag_ok : edgeOk2 agS dr4 hdN 13 wEAg.S0 limA = true ∧ edgeOk2 agS dr4 frN 13 wEAg.S0 limA = true ∧
    (dr4.dirty ++ limA).all (covered agS [] dr4 hdN) = true ∧
    (dr4.dirty ++ limA).all (covered agS [] dr4 frN) = true := by
  decide +kernel

theorem pe_sg : (sv (sg pe' sq wEPe.S1) 222 = lo32 47 ∧ sv (sg pe' sq wEPe.S1) 223 = .un .trunc .W32 (.var 51)) ∧
    (sv (sg sf sq wESf.S0) 222 = lo32 47 ∧ sv (sg sf sq wESf.S0) 223 = .un .trunc .W32 (.var 51)) := by
  decide +kernel

theorem sq_ok : enOk (102 :: enGh) sq' sv' wESq.S2 = true ∧ sv (sg sq' sv' wESq.S2) 220 = hi32 105 ∧
    sv (sg sq' sv' wESq.S2) 221 = lo32 106 ∧ sv (sg sq' sv' wESq.S2) 222 = lo32 222 ∧
    sv (sg sq' sv' wESq.S2) 223 = lo32 223 ∧ sv (sg sq' sv' wESq.S2) 224 = lo32 146 ∧
    sv (sg sq' sv' wESq.S2) 225 = dnfS := by
  decide +kernel

theorem sv_ok : enOk enGh sv' ck wESv.S4 = true ∧
    (∀ j ∈ [220, 221, 222, 223, 224, 225], sv (sg sv' ck wESv.S4) j = .var j) ∧
    sv (sg sv' ck wESv.S4) 230 = segT ∧ sv (sg sv' ck wESv.S4) 231 = nS 6 ∧
    sv (sg sv' ck wESv.S4) 232 = reachT ∧ sv (sg sv' ck wESv.S4) 233 = stopT := by
  decide +kernel

theorem ps_free : stFree none pe.S = true ∧ stFree none sq.S = true := by decide +kernel

/-! ## The end's facts across a step -/

section
variable [Host] {c : Ctx} {X : PredX} {A B : Cut2} {a : List Arg} {σ σ' : RtState} {g g' : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {d d' : DataMem} {own bs : List Region}

theorem EndD.move (h : EndD c X a g d) (hc : PCore c X.u (c.es0 ++ X.es') X.bl own X.tb σ d) (hs : Same c σ σ' bs d d')
    (ho : ∀ b ∈ endOwn X g, b ∈ X.bl ++ own ∧ ∀ y ∈ bs, Apart b.1 b.2 y.1 y.2 ∧ y ∈ X.bl ++ own)
    (hg : ∀ j ∈ (102 :: enGh), g' j = g j) : EndD c X a g' d' where
  ghosts := h.ghosts.congr fun j hj ↦ hg j (by revert j; decide)
  data := h.data.move h.ghosts hc hs (fun b hb ↦ ho b (by
    unfold endOwn; simp only [List.mem_append] at hb ⊢; tauto)) fun j hj ↦ hg j (by revert j; decide)
  args := h.args
  aLen := (hg 152 (by decide)).trans h.aLen
  aCap := by rw [hg 150 (by decide)]; exact h.aCap
  aEl := by
    rw [hg 151 (by decide)]
    exact h.aEl.move h.aCap hc hs fun b hb ↦ ho b (by unfold endOwn; simp only [List.mem_append]; tauto)

omit [Host] in
theorem endOwn_congr (hg : ∀ j ∈ enGh, g' j = g j) : endOwn X g' = endOwn X g := by
  unfold endOwn
  rw [hg 108 (by decide), hg 109 (by decide), hg 141 (by decide), hg 140 (by decide), hg 150 (by decide),
    hg 151 (by decide), hg 90 (by decide)]

theorem en_gh {gh : List Nat} (h : enOk gh A B S = true) {E : Env} : ∀ j ∈ gh, gOf (sg A B S) E j = E.vars j := fun j hj ↦ by
  simp only [enOk, Bool.and_eq_true] at h
  show (sv (sg A B S) j).eval E = _
  rw [of_decide_eq_true (List.all_eq_true.mp h.2 j hj)]
  rfl

/-- **An edge of the end**, to a template without windows. -/
theorem PHeld.en (hpre : EntryPre c) (hL : Layout c) {gh : List Nat}
    (h : PHeld c X.it X.u (c.es0 ++ X.es') X.bl own X.tb σ A g st) (hra : A.rs = baseRs)
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hd : enOk gh A B S = true) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    (hrs : B.rs = baseRs) (hbd : B.bounds = spillAligned ++ []) (hal : B.aliases = []) :
    PHeld c X.it X.u (c.es0 ++ X.es') X.bl own X.tb σ B (gOf (sg A B S) (A.envAt c.k g st.data)) st' ∧
      Same c σ σ [] st.data.dmem st'.data.dmem := by
  simp only [enOk, Bool.and_eq_true] at hd
  exact h.next hpre hL (ra := []) (by rw [hra, List.append_nil]) hm (rest := []) (by rw [hrs, List.append_nil]) hbd
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc sg_low limA_fr limA_64 hd.1.1 hd.1.2
    (fun _ hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd (hal ▸ hq) List.not_mem_nil)
    fun _ hq ↦ absurd hq List.not_mem_nil

/-- An edge that keeps the end's facts. -/
theorem AtQ.en (hpre : EntryPre c) (hL : Layout c) (h : AtQ c X A a σ g st) (hra : A.rs = baseRs)
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hd : enOk (102 :: enGh) A B S = true)
    (hpc : st'.pc = Host.addrOf (c.k + B.i)) (hrs : B.rs = baseRs) (hbd : B.bounds = spillAligned ++ [])
    (hal : B.aliases = []) : AtQ c X B a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' := by
  have hg : ∀ j ∈ (102 :: enGh), gOf (sg A B S) (A.envAt c.k g st.data) j = g j := en_gh hd
  obtain ⟨h1, h2⟩ := h.held.en hpre hL hra hm hd hpc hrs hbd hal
  rw [← endOwn_congr (X := X) fun j hj ↦ hg j (List.mem_cons_of_mem _ hj)] at h1
  exact ⟨h1, h.fin.move h.held.core h2 (fun b hb ↦ ⟨List.mem_append_right _ hb, fun _ hy ↦ absurd hy List.not_mem_nil⟩) hg⟩

end

/-! ## The steps -/

theorem lit_add (x : BitVec 64) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ps_of [Kraken.Labels] {c : Ctx} {X : PredX} {g : Nat → BitVec 64} (hM : PredM c X) (hG : PredG c X g) {g' : Nat → BitVec 64} {E : Env} (hE : E.vars = g)
    (h1 : g' 222 = (lo32 47).eval E) (h2 : g' 223 = (Sym.un .trunc .W32 (.var 51)).eval E) : PS c X g' := by
  have hpc := hG.pc
  have h0 : X.y.2.1.pc < 2 ^ 32 := by omega
  constructor
  · rw [h1, ev_lo32 (E := E) (v := X.y.2.1.pc) (by rw [hE]; exact hpc), BitVec.toNat_ofNat]
    omega
  · rw [h2]
    show ((b32 (E.vars 51)).setWidth 64).toNat % 2 ^ 32 = _
    rw [hE, hG.stream, b32_lit, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := hM.ms32
    omega

section
variable [Host] {c : Ctx} {X : PredX} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st : MachineState} (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) {R : MachineState → Prop}
include hp hpre hL

/-- **From `predict`'s end** (989): iteration 1's cursors dropped. -/
theorem pe_step (hM : PredM c X) (hfree : FreeSpec c.rt (c.S + walkFrame)) (h : AtE c X pe a σ g st)
    (k : ∀ σ' g' st', AtQ c X sq a σ' g' st' → PS c X g' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h' := h.held.ret 1049 ps_free.1
  have e : predOwn X g = ((⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8 ++
      (⟨g 150, g 151⟩ : VecHdr).block 48) ++ ((hdA g).block 8 ++ [(g 90, 32 * X.f1.length)]) := rfl
  refine At2.walk hp h'.at2 wEPe ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (hdA g).cap ≠ 0 := by
      exact cap_pos (v := hdA g) rfl (not_T hc'.1)
    have h2 := h'
    rw [e] at h2
    have hap := h2.core.apart.2
    refine (PHeld.freeVec (B := sf) hpre hL hfree h2 h0 rfl hm pe_ok.2.2.2.2.1 pe_ok.2.2.2.2.2 rfl limA_fr
      (by decide) hpc rfl rfl rfl pe_ok.1 pe_ok.2.1).bind fun st2 ⟨σ', h3, hs⟩ ↦ ?_
    have hQ : AtQ c X sf a σ' g st2 := ⟨h3, h.fin.move h2.core hs (fun b hb ↦ by
      obtain ⟨-, q2, -⟩ := List.pairwise_append.mp hap
      obtain ⟨-, q3, q4⟩ := List.pairwise_append.mp q2
      obtain ⟨-, -, q5⟩ := List.pairwise_append.mp q3
      have hb' := List.mem_append.mp hb
      refine ⟨List.mem_append_right _ ?_, fun y hy ↦ ⟨?_, by simp only [List.mem_append]; tauto⟩⟩
      · rcases hb' with hb | hb
        · exact List.mem_append_left _ hb
        · exact List.mem_append_right _ (List.mem_append_right _ hb)
      · rcases hb' with hb | hb
        · exact q4 b hb y (List.mem_append_left _ hy)
        · exact ProverX64V3Clmul.KeccakGkr.apart_symm (q5 y hy b hb)) fun _ _ ↦ rfl⟩
    refine At2.walk hp hQ.held.at2 wESf ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact k _ _ _ (hQ.en hpre hL (B := sq) rfl hm pe_ok.2.2.2.1 hpc rfl rfl rfl)
      (ps_of hM hQ.fin.ghosts (E := sf.envAt c.k g st2.data) rfl
        (by show (sv _ _).eval _ = _; rw [pe_sg.2.1]) (by show (sv _ _).eval _ = _; rw [pe_sg.2.2]))
  · have h0 : (hdA g).cap = 0 := by
      exact cap_zero (v := hdA g) rfl (not_F hc'.1)
    have h2 := h'
    rw [e, block_nil h0, List.nil_append] at h2
    have hQ : AtQ c X pe' a σ g st := ⟨h2, h.fin⟩
    exact k _ _ _ (hQ.en hpre hL (B := sq) rfl hm pe_ok.2.2.1 hpc rfl rfl rfl)
      (ps_of hM hQ.fin.ghosts (E := pe'.envAt c.k g st.data) rfl
        (by show (sv _ _).eval _ = _; rw [pe_sg.1.1]) (by show (sv _ _).eval _ = _; rw [pe_sg.1.2]))

omit hp hpre hL in
/-- `TOPOLOGY`, in the template's region 12. -/
theorem AtQ.topo {A : Cut2} (h : AtQ c X A a σ g st) (hra : A.rs = baseRs) : ∃ perf eff,
    (A.envAt c.k g st.data).load 12 0 8 = BitVec.ofNat 64 perf ∧ (A.envAt c.k g st.data).load 12 8 8 = BitVec.ofNat 64 eff ∧
      (A.envAt c.k g st.data).load 12 16 4 = 0#64 ∧ c.threads = perf + eff ∧ c.threads < 2 ^ 64 := by
  obtain ⟨perf, eff, h1, h2, h3, h4, -⟩ := c.E.topo _ (c.virt st.data.dmem) _ h.held.core.sofar.pool
  have hb : (A.envAt c.k g st.data).base 12 = addrOf topologyLabel :=
    Env.base_eq (n := 20) (show (A.regions g)[12]? = _ by
      rw [Merge.regions_of h.held.baseG (rest := []) (by rw [hra, List.append_nil])]; rfl)
  refine ⟨perf, eff, eval_load (by rw [hb, BitVec.add_zero]; exact h1), eval_load (by rw [hb]; exact h2),
    eval_load (v := 0) (by rw [hb]; exact h3), h4, ?_⟩
  rcases h.held.core.site.pool with ⟨P, l, hs, -⟩ | ⟨I, off, line, hs, -⟩
  · exact Nat.lt_trans hs.ctx.T59 (by decide)
  · exact hs.lt

/-- **The prediction put together** (1051 to 1086). -/
theorem sq_step (hM : PredM c X) (h : AtQ c X sq a σ g st) (hS : PS c X g)
    (k : ∀ g' st', AtQ c X sv' a σ g' st' → PW c X g' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h' : AtQ c X sq' a σ g st := ⟨h.held.ret 1677 ps_free.2, h.fin⟩
  have hsz := (h.held.core.pre hpre hL).streams_le
  have hne : (SBool.cmp .eq .W64 (.var 108) (.lit 18446744073709551615)).eval (sq'.envAt c.k g st.data) = false := by
    show (g 108 == BitVec.ofNat 64 18446744073709551615) = false
    rw [beq_eq_false_iff_ne, h.fin.ghosts.len2]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨_, _, -, -, h16, -, -⟩ := h'.topo rfl
  refine At2.walk hp h'.held.at2 wESq ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hne.symm.trans hc'.2.1) (by decide)
  · exact absurd (hne.symm.trans hc'.2.1) (by decide)
  · exfalso
    have := hc'.1
    simp only [SBool.eval, Sym.eval, h16] at this
    exact absurd this (by decide)
  · have hG := h.fin.ghosts
    have ev : ∀ {j : Nat} {x : Sym}, sv (sg sq' sv' wESq.S2) j = x →
        gOf (sg sq' sv' wESq.S2) (sq'.envAt c.k g st.data) j = x.eval (sq'.envAt c.k g st.data) := fun hj ↦ by
      show (sv _ _).eval _ = _
      rw [hj]
    obtain ⟨-, e1, e2, e3, e4, e5, e6⟩ := sq_ok
    have m : ∀ {x : BitVec 64} {v : Nat}, v < 2 ^ 32 → x = BitVec.ofNat 64 v → x.toNat % 2 ^ 32 = v := fun {x v} hv hx ↦ by
      rw [hx, BitVec.toNat_ofNat]; omega
    have hpc32 := hS.pc
    have hms32 := hS.ms
    have hst := hG.stride
    have hnf := hG.nf2
    have hn1 := hG.nf1
    have hle := hM.nfLe
    have hfp : X.u.2.1.fp < 2 ^ 28 := h.held.core.going.fp
    refine k _ _ (h'.en hpre hL (B := sv') rfl hm sq_ok.1 hpc rfl rfl rfl)
      ⟨⟨m (by omega) ((ev e3).trans (ev_lo32 (E := sq'.envAt c.k g st.data) hS.pc)),
          m (by omega) ((ev e4).trans (ev_lo32 (E := sq'.envAt c.k g st.data) hS.ms))⟩,
        m (by omega) ((ev e1).trans (ev_hi32 (E := sq'.envAt c.k g st.data) hG.fp2)),
        m (by omega) ((ev e2).trans (ev_lo32 (E := sq'.envAt c.k g st.data) hG.nf2)),
        m (by omega) ((ev e5).trans (ev_lo32 (E := sq'.envAt c.k g st.data) hG.stride)), ?_⟩
    rw [ev e6]
    show (ext .W32 (b32 ((lo32 106).eval _) - b32 ((lo32 62).eval _))).toNat % 2 ^ 32 = _
    rw [ev_lo32 (E := sq'.envAt c.k g st.data) hG.nf2, ev_lo32 (E := sq'.envAt c.k g st.data) hG.nf1, b32_lit, b32_lit]
    show ((BitVec.ofNat 32 X.u.2.1.nextFree - BitVec.ofNat 32 X.t.2.1.nextFree).setWidth 64).toNat % 2 ^ 32 = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

omit hp in
/-- `.LCPI485_1`'s first word. -/
theorem AtQ.lcpi {A : Cut2} (h : AtQ c X A a σ g st) (hra : A.rs = baseRs) :
    (A.envAt c.k g st.data).load 11 0 8 = BitVec.ofNat 64 2 := by
  have hb : (A.envAt c.k g st.data).base 11 = addrOf Serial.lcpi1 :=
    Env.base_eq (n := 16) (show (A.regions g)[11]? = _ by
      rw [Merge.regions_of h.held.baseG (rest := []) (by rw [hra, List.append_nil])]; rfl)
  have ht := ((h.held.core.pre hpre hL).runRo.1 (Serial.lcpi1, [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
  refine eval_load ?_
  rw [hb, BitVec.add_zero]
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have := ht i (by show i < 16; omega)
  refine this.trans ?_
  interval_cases i <;> rfl

omit hp in
/-- **`Checks 3`** from the qualified prediction (1123). -/
theorem ck_step (hM : PredM c X) (h : AtQ c X sv' a σ g st) (hW : PW c X g) {st' : MachineState}
    (hm : Match (sv'.envAt c.k g st.data) wESv.S4 st'.data) (hpc : st'.pc = Host.addrOf (c.k + 1123)) (hn : 21 < X.n)
    (hseg : segT.eval (sv'.envAt c.k g st.data) = BitVec.ofNat 64 (segmentCount X.n c.threads))
    (hT : c.threads < 2 ^ 64)
    (hrc : reachT.eval (sv'.envAt c.k g st.data) = BitVec.ofNat 64 (reach (X.pred c a) X.n))
    (hq : qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
      (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = true) :
    Checks c 3 X.s X.y X.u (X.pred c a) X.n X.es' X.bl (endOwn X g) σ X.tb st' := by
  obtain ⟨h1, h2⟩ := h.held.en hpre hL (B := ck) rfl hm sv_ok.1 hpc rfl rfl rfl
  have hg := en_gh sv_ok.1 (E := sv'.envAt c.k g st.data)
  have hF : EndD c X a g st'.data.dmem :=
    h.fin.move h.held.core h2 (fun b hb ↦ ⟨List.mem_append_right _ hb, fun _ hy ↦ absurd hy List.not_mem_nil⟩) fun _ _ ↦ rfl
  have ev : ∀ {j : Nat} {x : Sym}, sv (sg sv' ck wESv.S4) j = x →
      gOf (sg sv' ck wESv.S4) (sv'.envAt c.k g st.data) j = x.eval (sv'.envAt c.k g st.data) := fun hj ↦ by
    show (sv _ _).eval _ = _
    rw [hj]
  have h3 := h.lcpi hpre hL rfl
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := sv_ok
  have gw : ∀ j ∈ [220, 221, 222, 223, 224, 225], gOf (sg sv' ck wESv.S4) (sv'.envAt c.k g st.data) j = g j :=
    fun j hj ↦ ev (s1 j hj)
  have g230 := (ev s2).trans hseg
  have g231 := (ev s3).trans (nS_ev (E := sv'.envAt c.k g st.data) h.fin.ghosts.n (by omega) (by decide))
  have g232 := (ev s4).trans hrc
  have g233 := (ev s5).trans (stopT_ev (E := sv'.envAt c.k g st.data) h3 h.fin.ghosts.pc)
  generalize gOf (sg sv' ck wESv.S4) (sv'.envAt c.k g st.data) = g' at *
  have hG := h.fin.ghosts
  have hra : ck.rs = baseRs ++ [] := (List.append_nil _).symm
  -- the frame's words
  have w8 : ∀ {o j : Nat} {v : BitVec 64}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ ck.words → g' j = v →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 8 v.toNat := fun {o j v} hw hv ↦ hv ▸ h1.word8 hra hw
  have w4 : ∀ {o j v : Nat}, (⟨0, o + 8, 4, .var j⟩ : Write) ∈ ck.words → j ∈ [220, 221, 222, 223, 224, 225] →
      (g j).toNat % 2 ^ 32 = v → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 4 v := fun {o j v} hw hj hv ↦ by
    have := h1.word hra hw
    rw [show (Sym.var j).eval (ck.envAt c.k g' st'.data) = g' j from rfl, gw j hj] at this
    exact hv ▸ this
  have hsz := (h.held.core.pre hpre hL).streams_le
  have t : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun hn ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hq' := qual_iff.mp hq
  have hdl : (X.pred c a).dcur.length = X.u.2.1.streams.size := by
    show (List.zipWith _ _ _).length = _
    rw [List.length_zipWith, at2_len, at1_len, hM.streams, Nat.min_self]
  have hsz' : X.u.2.1.streams.size < 2 ^ 64 := by omega
  have h47 := hM.n47
  have hnf0 : X.y.2.1.nextFree < 2 ^ 32 := by have := hG.nf0; omega
  have hr28 := hq'.2.2
  have hpc32 := hG.pc
  exact
    { base := base_of_at2 h1.at2 (rs := []) (al := []) (ro := []) (born := []) (vregs := [(.mm0, [.var 233, .var 234])])
        (ret := 0) (labs := []) (bnds := []) (dty := []) rfl hL h1.df h1.core.sofar
      k3 := Nat.le_refl _
      kFirst := by decide
      walk := hM.walk
      cont := hM.cont
      rows := hM.rows
      site := h1.core.site
      rest := hM.checks h.fin.args hq
      pc := rfl
      mark := hM.mark
      nLen := hM.nLen
      qual := ⟨_, _, Nat.le_trans hM.nf0Le hM.nfLe, hq⟩
      stride := Nat.sub_pos_of_lt hM.fpLt
      argsFit := hM.fit hn hnf0 h.fin.args (by
        have := hq'.1.2
        rwa [show (X.pred c a).stride = X.f1.length from hM.f1Len.symm] at this)
      curs := by
        rw [show (X.pred c a).at2.cursors.length = X.u.2.1.streams.size from at2_len c X, hdl, Nat.min_self]
        omega
      pre := h1.core.pre hpre hL
      slots := ⟨X.it, sc_headSlots h1.at2 (rs := []) (al := []) (ro := []) (born := [])
        (vregs := [(.mm0, [.var 233, .var 234])]) (ret := 0) (labs := []) (bnds := []) (dty := []) rfl h1.baseG⟩
      pred := by
        refine ⟨⟨g 108, g 109⟩, ⟨g 141, g 140⟩, ⟨g 150, g 151⟩, [(g 90, 32 * X.f1.length)], ?_, ?_, rfl, _,
          h1.word hra (o := 7) (n := 1) (v := .var 101) (by decide), fun _ ↦ ⟨_, rfl, ?_⟩, fun hf ↦ absurd ?_ hf⟩
        · exact
            { cursors := by
                refine ⟨w8 (o := 328) (by decide) (hg 108 (by decide)), ?_, ?_, ?_⟩
                · rw [lit_add]; exact w8 (o := 336) (by decide) (hg 109 (by decide))
                · rw [lit_add, show (X.pred c a).at2.cursors.length = X.u.2.1.streams.size from at2_len c X, ← t hsz']
                  exact w8 (o := 344) (by decide) ((hg 108 (by decide)).trans hG.len2)
                · show (X.at2 c).cursors.length ≤ (g 108).toNat
                  rw [at2_len, hG.len2, t hsz']
              cursor := hF.data.curs
              fp := by rw [lit_add]; exact w4 (o := 352) (by decide) (by decide) hW.fp
              nextFree := by rw [lit_add]; exact w4 (o := 356) (by decide) (by decide) hW.nf
              dcurs := by
                rw [hdl]
                refine ⟨?_, ?_, ?_, hG.capD⟩
                · rw [lit_add]; exact w8 (o := 360) (by decide) (hg 141 (by decide))
                · rw [lit_add, lit_add]; exact w8 (o := 368) (by decide) (hg 140 (by decide))
                · rw [lit_add, lit_add, ← t hsz']
                  exact w8 (o := 376) (by decide) ((hg 132 (by decide)).trans hG.lenD)
              dcur := hF.data.steps
              pc := by rw [lit_add]; exact w4 (o := 408) (by decide) (by decide) hW.pc
              stream := by rw [lit_add]; exact w4 (o := 412) (by decide) (by decide) hW.ms
              stride := by
                rw [lit_add, show (X.pred c a).stride = X.f1.length from hM.f1Len.symm]
                exact w4 (o := 416) (by decide) (by decide) hW.stride
              dnf := by rw [lit_add]; exact w4 (o := 420) (by decide) (by decide) hW.dnf }
        · have hal : a.length < 2 ^ 64 := Nat.lt_of_le_of_lt h.fin.aCap (g 150).isLt
          exact
            { hdr := by
                refine ⟨w8 (o := 384) (by decide) (hg 150 (by decide)), ?_, ?_, h.fin.aCap⟩
                · rw [lit_add]; exact w8 (o := 392) (by decide) (hg 151 (by decide))
                · rw [lit_add, show (X.pred c a).args.length = (BitVec.ofNat 64 a.length).toNat from (t hal).symm]
                  exact w8 (o := 400) (by decide) ((hg 152 (by decide)).trans h.fin.aLen)
              cell := hF.aEl.cell
              off := hF.aEl.off
              ratio := hF.aEl.ratio }
        · exact w8 (o := 48) (by decide) (hg 90 (by decide))
        · show (g' 101).toNat % 256 ^ 1 = 0
          rw [hg 101 (by decide)]
          exact hG.flag
      segs := by
        have hs : segmentCount X.n c.threads < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hT
        exact t hs ▸ w8 (o := 72) (by decide) g230
      nWord := t (n := X.n) (by omega) ▸ w8 (o := 112) (by decide) ((hg 57 (by decide)).trans hG.n)
      n6 := t (n := X.n - 6) (by omega) ▸ w8 (o := 480) (by decide) g231
      reach := t (n := reach (X.pred c a) X.n) (by omega) ▸ w8 (o := 256) (by decide) g232
      stop := t (n := 2 + 2 ^ 32 * X.y.2.1.pc) (by omega) ▸ w8 (o := 128) (by decide) g233
      xmm0 := by
        have := h1.at2.m.vregs .mm0 [.var 233, .var 234] (by decide) 0 (by decide)
        exact this.trans g233
      r14 := h1.at2.m.regs .r14 (.lit 3) (by decide)
      r12 := (h1.at2.m.regs .r12 (.var 51) (by decide)).trans ((hg 51 (by decide)).trans hG.stream)
      r13 := by
        refine (h1.at2.m.regs .r13 (.ptr 4 0) (by decide)).trans ?_
        show (ck.envAt c.k g' st'.data).base 4 + BitVec.ofInt 64 0 = _
        rw [Env.base_eq (n := 288) (show (ck.regions g')[4]? = _ by rw [Merge.regions_of h1.baseG hra]; rfl)]
        exact BitVec.add_zero _
      ownLive := fun b hb ↦ ⟨h1.core.sofar.live_of_lv (List.mem_append_right _ hb), h1.core.pos (List.mem_append_right _ hb)⟩
      ownApart := h1.core.apart }

/-- **The prediction dropped, then the loop's head.** -/
theorem dr_step (hM : PredM c X) (hfree : FreeSpec c.rt (c.S + walkFrame)) (h : AtQ c X sv' a σ g st) {st' : MachineState}
    {S : SState} (hd : drOk S = true)
    (hm : Match (sv'.envAt c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (c.k + 1545))
    (hq : qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
      (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = false) :
    Eventually (step1 Host.exe) (Quit c X.y X.u X.es' X.bl X.tb) st' := by
  have hx := hM.unq h.fin.args hq
  obtain ⟨hc, hE⟩ := hM.back hx
  refine Eventually.mono ?_ fun _ h ↦ ⟨hx, h⟩
  have ev : ∀ {j i : Nat}, sv (sg sv' dr0 S) j = .var i →
      gOf (sg sv' dr0 S) (sv'.envAt c.k g st.data) j = g i := fun hj ↦ by
    show (sv _ _).eval _ = _
    rw [hj]
    rfl
  obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := of_decide_eq_true hs
  have h1 := (h.held.en hpre hL (B := dr0) rfl hm hd hpc rfl rfl rfl).1
  have eo : endOwn X g = (⟨g 108, g 109⟩ : VecHdr).block 8 ++ ((⟨g 141, g 140⟩ : VecHdr).block 8 ++
      ((⟨g 150, g 151⟩ : VecHdr).block 48 ++ [(g 90, 32 * X.f1.length)])) := by
    unfold endOwn; simp only [List.append_assoc]
  rw [eo] at h1
  have hD : DropG ⟨g 108, g 109⟩ ⟨g 141, g 140⟩ ⟨g 150, g 151⟩ [(g 90, 32 * X.f1.length)]
      (gOf (sg sv' dr0 S) (sv'.envAt c.k g st.data)) :=
    ⟨ev e1, ev e2, ev e3, ev e4, ev e5, ev e6, .inl ⟨by rw [ev e7]; exact h.fin.ghosts.flag, _, rfl, ev e8⟩⟩
  generalize gOf (sg sv' dr0 S) (sv'.envAt c.k g st.data) = g1 at h1 hD
  refine (drop_walk hp hpre hL hfree hD h1).bind fun st2 ⟨σ', h2⟩ ↦ ?_
  have hF : FlagG [(g 90, 32 * X.f1.length)] (gOf agS (dr4.envAt c.k g1 st2.data)) := by
    rcases hD.flag with ⟨f1, f2⟩ | ⟨-, f2⟩
    · exact .inl ⟨f1, f2⟩
    · cases f2
  have flg : ∀ {b : Bool}, (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 205)) (.lit 0))).eval (dr4.envAt c.k g1 st2.data) = b →
      (((gOf agS (dr4.envAt c.k g1 st2.data)) 101).toNat % 256 ≠ 0 ↔ b = true) := fun {b} hb ↦
    flag_ev (E := { dr4.envAt c.k g1 st2.data with vars := gOf agS (dr4.envAt c.k g1 st2.data) }) hb
  have low : ∀ q ∈ agS, 45 ≤ q.1 := by decide
  refine At2.walk hp h2.at2 wEAg ⟨trivial, trivial, trivial⟩
    ⟨fun st3 ⟨hm, hc', hpc⟩ ↦ ?_, fun st3 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (to_head hpre hL hF (h2.next hpre hL (ra := []) rfl hm (B := hdN) (rest := []) rfl (bd := []) rfl
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc low limA_fr limA_64 ag_ok.1 ag_ok.2.2.1
      (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)
      fun _ hq ↦ absurd hq List.not_mem_nil).1 ((flg hc'.1).2 rfl) hc hE)
  · exact to_1591 hp hfree hpre hL hF (h2.next hpre hL (ra := []) rfl hm (B := frN) (rest := []) rfl (bd := []) rfl
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) hpc low limA_fr limA_64 ag_ok.2.1 ag_ok.2.2.2
      (fun _ hq ↦ absurd hq List.not_mem_nil) (fun _ hq ↦ absurd hq List.not_mem_nil)
      fun _ hq ↦ absurd hq List.not_mem_nil).1 (fun h' ↦ by cases (flg hc'.1).1 h') hc hE

/-- **The qualification** (1086): `Checks 3`, or the loop's head. -/
theorem sv_step (hM : PredM c X) (hfree : FreeSpec c.rt (c.S + walkFrame)) (h : AtQ c X sv' a σ g st) (hW : PW c X g)
    (kc : ∀ p own σ' st', Checks c 3 X.s X.y X.u p X.n X.es' X.bl own σ' X.tb st' → R st')
    (kn : ∀ st', Quit c X.y X.u X.es' X.bl X.tb st' → R st') : Eventually (step1 Host.exe) R st := by
  have hG := h.fin.ghosts
  obtain ⟨perf, eff, l0, l8, -, hT, hT64⟩ := h.topo rfl
  have hn := hM.n6 h.held.core.going.go
  have h47 := hM.n47
  have hf1 := hM.f1Low
  have hfp : X.u.2.1.fp < 2 ^ 28 := h.held.core.going.fp
  have hw1 := hW.dnf
  have hw2 := hG.nf0
  have hw3 := hG.nf2
  have hw4 := hG.nf1
  have hle := hM.nf0Le
  set E := sv'.envAt c.k g st.data with hE
  have hseg := segT_ev (E := E) hG.n (by omega) (by omega) l0 l8 hT hT64
  have hs64 : segmentCount X.n c.threads < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hT64
  have t4 := q4_ev (E := E) hW.dnf hG.nf1 hG.nf0 hM.nf0Le
  have t5 := q5_ev (E := E) hseg hs64
  have hprod : X.f1.length * (X.n - 2) ≤ 2 ^ 16 * 2 ^ 47 := Nat.mul_le_mul hf1 (by omega)
  have t6 := gt_ev (E := E) (resT_ev hG.n (by omega) hW.fp hW.stride) (ev_lo32 hG.nf0) (by omega) (by omega)
  have hrc := reachT_ev (E := E) hG.n (by omega) hW.nf hW.dnf
  have hst : (X.pred c a).stride = X.f1.length := hM.f1Len.symm
  have q2 : (X.pred c a).at2.fp + (X.n - 3 + 1) * (X.pred c a).stride = X.u.2.1.fp + X.f1.length * (X.n - 2) := by
    rw [hst, show X.n - 3 + 1 = X.n - 2 by omega, Nat.mul_comm]
    rfl
  have no : ¬ (qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
      (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = true) →
      ∀ (S : SState), drOk S = true → ∀ st', Match E S st'.data → st'.pc = Host.addrOf (c.k + 1545) → Eventually (step1 Host.exe) R st' :=
    fun hq S hd st' hm hpc ↦ (dr_step hp hpre hL hM hfree h hd hm hpc (Bool.eq_false_iff.mpr hq)).mono kn
  refine At2.walk hp h.held.at2 wESv ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hy : ¬ X.u.2.1.nextFree - X.t.2.1.nextFree = X.t.2.1.nextFree - X.y.2.1.nextFree := by
      simpa using t4.symm.trans hc'.1
    exact no (fun hq ↦ hy (qual_iff.mp hq).2.1) _ dr_oks.1 st' hm hpc
  · have hy : segmentCount X.n c.threads < 2 := of_decide_eq_true (t5.symm.trans hc'.1)
    exact no (fun hq ↦ by have := (qual_iff.mp hq).1.1; omega) _ dr_oks.2.1 st' hm hpc
  · have hy := of_decide_eq_true (t6.symm.trans hc'.1)
    exact no (fun hq ↦ by have := (qual_iff.mp hq).1.2; rw [q2] at this; omega) _ dr_oks.2.2.1 st' hm hpc
  · have hx6 := of_decide_eq_false (t6.symm.trans hc'.2.1)
    have hd1 : X.u.2.1.nextFree - X.t.2.1.nextFree < 2 ^ 32 := by omega
    by_cases hf0 : X.n ≤ 2 ^ 32 + 2
    · have hr2 : (X.n - 3) * (X.u.2.1.nextFree - X.t.2.1.nextFree) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have t7 := gt_ev (E := E) hrc (b := .lit 268435455) rfl (by omega) (by decide)
      have hy := of_decide_eq_true (t7.symm.trans hc'.1)
      exact no (fun hq ↦ by
        have h1 := (qual_iff.mp hq).2.2
        have h2 : reach (X.pred c a) X.n = X.u.2.1.nextFree + (X.n - 3) * (X.u.2.1.nextFree - X.t.2.1.nextFree) := rfl
        omega) _ dr_oks.2.2.2 st' hm hpc
    · have h1 : 1 ≤ X.f1.length := by have := hM.f1Len; have := hM.fpLt; omega
      have := Nat.mul_le_mul_right (X.n - 2) h1
      omega
  · have hx6 := of_decide_eq_false (t6.symm.trans hc'.2.1)
    have hx5 := of_decide_eq_false (t5.symm.trans hc'.2.2.1)
    have hx4 : X.u.2.1.nextFree - X.t.2.1.nextFree = X.t.2.1.nextFree - X.y.2.1.nextFree := by
      simpa using t4.symm.trans hc'.2.2.2.1
    have h1 : 1 ≤ X.f1.length := by have := hM.f1Len; have := hM.fpLt; omega
    have h1' := Nat.mul_le_mul_right (X.n - 2) h1
    have hr2 : (X.n - 3) * (X.u.2.1.nextFree - X.t.2.1.nextFree) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have t7 := gt_ev (E := E) hrc (b := .lit 268435455) rfl (by omega) (by decide)
    have hx7 := of_decide_eq_false (t7.symm.trans hc'.1)
    have hq : qualifies (X.pred c a) X.n X.y.2.1.nextFree ((X.at1 c).nextFree - X.y.2.1.nextFree)
        (segmentCount X.n c.threads) (execDriver (T := GPow) c.plan).maxCells = true :=
      qual_iff.mpr ⟨⟨by omega, by rw [q2]; omega⟩, hx4, by
        have h2 : reach (X.pred c a) X.n = X.u.2.1.nextFree + (X.n - 3) * (X.u.2.1.nextFree - X.t.2.1.nextFree) := rfl
        omega⟩
    exact .done _ (kc _ _ σ st' (ck_step hpre hL hM h hW hm hpc hn hseg hT64 hrc hq))

/-- **From `predict`'s end** (989) to `Checks 3` or the loop's head. -/
theorem end_step (hM : PredM c X) (hfree : FreeSpec c.rt (c.S + walkFrame)) (h : AtE c X pe a σ g st)
    (kc : ∀ p own σ' st', Checks c 3 X.s X.y X.u p X.n X.es' X.bl own σ' X.tb st' → R st')
    (kn : ∀ st', Quit c X.y X.u X.es' X.bl X.tb st' → R st') : Eventually (step1 Host.exe) R st :=
  pe_step hp hpre hL hM hfree h fun _ _ _ h1 hS ↦ sq_step hp hpre hL hM h1 hS fun _ _ h2 hW ↦
    sv_step hp hpre hL hM hfree h2 hW kc kn

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
