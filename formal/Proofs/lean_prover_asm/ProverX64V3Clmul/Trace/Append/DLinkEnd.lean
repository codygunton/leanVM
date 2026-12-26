module

public import ProverX64V3Clmul.Trace.Append.DLinkB
public import ProverX64V3Clmul.Trace.Append.DLinkNew
public import ProverAsm.Heavy

/-!
# A dispatch's end linked, and its join (x86-64)

`AppendPre.dend_link`: from a table's dispatch's end (`DEnd`), the link before the table and the
dispatch's entry (`DEntry`), `drain`'s call or the inline path with `JPre` (`DLink`): the
publication's pool is the run's (`pub_pool_eq`) and what the dispatch leaves is `DFin`, which
`AppendPre.jpre` turns into `JPre`. `AppendPre.xend_link` is the same for `XOR` (`XEnd`), whose
dispatch starts at the prologue's end and calls `__tls_get_addr` after the copy (`XCall`).

`hjoin_spec`, `hjoinX_spec`: `HJoin` and `HJoinX` from `drain`'s contract and the table's
trampoline's (`hjoin_of` after `dend_link`, `xend_link`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend ProverAsm.Statement.TranscriptTier

@[expose] public section

section
variable [Host]

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- **The prologue's end**, memory `d` changed from the entry only in the frame through the return
address: mapped where the entry is, the runtime's GOT slots in place. -/
theorem pro_end {d : DataMem} (hk : Kept m0.dmem d) (hso : SameOutside m0.dmem d (InRange (A.F - 8#64) 232)) :
    (∀ q, (d.get? q).isSome ↔ (m0.dmem.get? q).isSome) ∧ GotSlots A.σ0 d := by
  obtain ⟨eF, hF224, hlo, hrsp⟩ := hpre.pro.nums
  obtain ⟨⟨-, -, hmap⟩, -, -, -, hgs, hgo⟩ := hpre.pro.pre
  have hstk : ∀ q, InRange (A.F - 8#64) 232 q → scratchRet m0 (S + 224) q := fun q hq ↦ by
    have := toNat_of_inRange (by omega) hq
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
    omega
  refine ⟨fun q ↦ ⟨fun h ↦ ?_, fun h ↦ hk q h⟩,
    GotSlots.of_sameOutside hgs hso fun l hl i hi h' ↦ hgo l hl i hi (hstk _ h')⟩
  by_cases hq : InRange (A.F - 8#64) 232 q
  · have h1 := hstk q hq
    unfold scratchRet InRange at h1
    have := hmap _ h1
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · rwa [hso q hq] at h

/-- The `Pool`, the workers' array and the statics are not `IN_TASK`. -/
theorem pool_ne_it (h2 : 2 ≤ A.T) {q : BitVec 64}
    (hq : InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q) : q ≠ A.it := by
  rintro rfl
  rcases hq with h | h | h
  · exact (hpre.pool h2).itApart ⟨h2, .inl h⟩
  · exact (hpre.pool h2).itApart ⟨h2, .inr (.inl h)⟩
  · exact (hpre.pub .xor).pub.itStatics h

/-- A byte table `tb`'s resize keeps, not `IN_TASK`, is none of the inline path's writes. -/
theorem krd_not_pat (tb : Tbl) {q : BitVec 64} (hq : A.Krd tb q) (hne : q ≠ A.it) :
    ¬ (frameW tb A.F q ∨ InRange A.it 1 q ∨ False) := fun h ↦ by
  rcases h with h | h | h
  · exact hpre.krd_not_low tb hq (frameW_low (hpre.thyp tb).frame h)
  · exact hne (eq_of_inRange_one h)
  · exact h

/-- The `Pool` and the workers' array are none of the inline path's writes. -/
theorem pool_not_pat (tb : Tbl) (h2 : 2 ≤ A.T) {q : BitVec 64}
    (hq : InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q) :
    ¬ (frameW tb A.F q ∨ InRange A.it 1 q ∨ False) := fun h ↦ by
  rcases h with h | h | h
  · exact hpre.pool_not_low h2 ⟨h2, hq.elim (fun h' ↦ .inl h') fun h' ↦ .inr (.inl h')⟩
      (frameW_low (hpre.thyp tb).frame h)
  · exact hpre.pool_ne_it h2 (hq.elim (fun h' ↦ .inl h') fun h' ↦ .inr (.inl h')) (eq_of_inRange_one h)
  · exact h

omit hpre in
/-- **The pool after the inline path's writes**: from `PoolAt` at `dE`, memory `d` kept and, at the
`Pool`, the workers' array and the statics, as in `dE`. -/
theorem poolAt_pat {dE d : DataMem} (hE : PoolAt A.p A.wp A.T dE) (hk : Kept dE d)
    (hK : ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
      d.get? q = dE.get? q) : PoolAt A.p A.wp A.T d :=
  PoolAt.of_agree hE hk (fun q hq ↦ hK q (.inl hq)) (fun q hq ↦ hK q (.inr (.inl hq)))
    (fun q hq ↦ hK q (.inr (.inr hq)))

/-- **The runtime after the inline path's writes** (the frame's words and `IN_TASK`), neither of
them the runtime's. -/
theorem rtAt_pat (tb : Tbl) {σ : RtState} {d d' : DataMem} (hr : RtAt rt σ d) (hk : Kept d d')
    (hso : SameOutside d d' (fun q ↦ frameW tb A.F q ∨ InRange A.it 1 q ∨ False))
    (hlow : ∀ q, low A.F S q → ¬ σ.own q) (hit : ¬ σ.own A.it) : RtAt rt σ d' := by
  have hF := (hpre.thyp tb).frame
  refine RtAt.of_same hr hk hso (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
  · rcases hq with h | h | h
    · exact hlow q (frameW_low hF h)
    · rw [eq_of_inRange_one h]; exact hit
    · exact h.elim
  · rcases hq with h | h | h
    · exact (hpre.thyp tb).got l hl i hi (frameW_low hF h)
    · exact (hpre.pub tb).pub.itGot l hl i hi h
    · exact h

/-- `IN_TASK`: a byte table `tb`'s resize keeps. -/
theorem it_krd (tb : Tbl) : A.Krd tb A.it := (hpre.pub tb).pubK _ (.inr (.inl (inRange_self (by decide))))

/-- **Table `tb`'s dispatch's end, linked**: from the link before the table (memory `st0`'s, the
runtime at `σ`), its and the later tables' bytes the entry's (`Todo`), the dispatch's entry (`DEntry`)
and its end (`DEnd`), `DLink`. -/
theorem dend_link (tb : Tbl) {K0 : Nat} {σ : RtState} {st0 st : MachineState}
    (hl : Link rt S tb.idx A m0 σ st0.data.dmem) (hT : Todo S tb.idx A m0 σ st0.data.dmem)
    (he : DEntry tb K0 rt S Sw Sd (A.dg tb st0.data) σ st0)
    (h : DEnd tb K0 rt S Sw Sd st0.data σ st0.data.dmem A.F (A.Kd tb) (A.Zd tb) (A.Krd tb) (A.Bd tb)
      (A.g tb).Q (A.g tb).start A.it A.sf (A.g tb).c0 (A.g tb).cp0 (A.g tb).hc0 (A.g tb).src (A.g tb).bytes
      A.cell A.T A.w0 st) :
    DLink tb K0 rt S Sw Sd A m0 σ st0.data.dmem st := by
  have hF : FrameFit S A.F := (hpre.thyp tb).frame
  have hsw : Sw ≤ S := (hpre.pub tb).sw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlr⟩ := he.2.2.2.2.2
  have gsL : GotSlots σ st0.data.dmem := hlr.rt.2.2
  rcases h with ⟨σT, hv, dT, σ1, hc, cp, dp, p, wp, dC, hc1, h2, hpool, h13, hinv, hpw, hds⟩ |
    ⟨σT, hv, dT, σ1, hc, cp, dp, dC, hin, hinv, hds⟩ | hs
  · -- `drain`'s call: the publication's pool is the run's.
    have ha := hds.ast
    obtain ⟨rfl, rfl⟩ := hpre.pub_pool_eq tb (hl.pool h2) (fun q hq ↦ (ha.rs.keep q hq).1)
      (fun q hq ↦ have hp := hpre.pool_ds tb h2 hl hds ⟨h2, .inl hq⟩; hp.2.2.2.2.2.trans hp.2.2.1) hpool
    have hc1' := hc1
    obtain ⟨-, -, -, -, -, hrt, hfr, hit, hk, hso, -, -, -, -, harr, -⟩ := hc1'
    have hfin : DFin rt S Sw A m0 tb st0.data st0.data.dmem σ A.it σT hv dT σ1 hc cp dp dC
        (pubW tb A.F Sw A.it A.p A.wp A.T dC) σ1 st.data.dmem :=
      { link := hl
        gsL := gsL
        mapped := fun _ ↦ Iff.rfl
        arrE := fun h2 q hq ↦ hl.poolArr h2 q hq
        ds := hds
        tls := fun _ ↦ rfl
        hσ := ⟨rfl, fun _ h ↦ .inl h⟩
        rt := hrt
        kept := hk
        same := hso
        w := fun q hq ↦ by
          rcases hq with h | h | h | h | h
          · exact .inl (frameW_low hF h)
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl ⟨h2, h2, .inl h⟩))
          · exact .inr (.inr (.inl ⟨h2, (h.poolMem h2)⟩))
          · exact .inl (wakeSt_low hF hsw h)
        wLow := hpw
        arr := fun _ q hq ↦ harr q hq
        pfr := hfr
        it := hit }
    exact .inl ⟨σ1, _, _, _, _, dp, dC, rfl, rfl, h2, hc1,
      fun hk ↦ h13 (by cases tb <;> first | rfl | exact absurd hk (by decide)), hpool, hinv,
      hpre.jpre tb hfin st.data rfl, hpre.jnew tb hfin hT _⟩
  · -- The inline path: the frame's words and `IN_TASK` written.
    have ha := hds.ast
    obtain ⟨-, -, hfr, hit, hk, hso⟩ := hin.2.2.1
    have hKd : ∀ q, A.Krd tb q → q ≠ A.it → st.data.dmem.get? q = dC.get? q := fun q hq hne ↦
      hso q (hpre.krd_not_pat tb hq hne)
    have hfin : DFin rt S Sw A m0 tb st0.data st0.data.dmem σ A.it σT hv dT σ1 hc cp dp dC
        (fun q ↦ frameW tb A.F q ∨ InRange A.it 1 q ∨ False) σ1 st.data.dmem :=
      { link := hl
        gsL := gsL
        mapped := fun _ ↦ Iff.rfl
        arrE := fun h2 q hq ↦ hl.poolArr h2 q hq
        ds := hds
        tls := fun _ ↦ rfl
        hσ := ⟨rfl, fun _ h ↦ .inl h⟩
        rt := hpre.rtAt_pat tb ha.rs.rt hk hso (fun q hq ↦ (ha.rs.lowOk q hq).2.1)
          (ha.rs.keep _ (hpre.it_krd tb)).2.2.1
        kept := hk
        same := hso
        w := fun q hq ↦ by
          rcases hq with h | h | h
          · exact .inl (frameW_low hF h)
          · exact .inr (.inl h)
          · exact h.elim
        wLow := fun q hq hlq ↦ by
          rcases hq with h | h | h
          · exact .inl h
          · rw [eq_of_inRange_one h] at hlq; exact absurd hlq (hpre.krd_not_low tb (hpre.it_krd tb))
          · exact h.elim
        arr := fun h2 q hq ↦ hso q (hpre.pool_not_pat tb h2 (.inr hq))
        pfr := hfr
        it := hit }
    refine .inr (.inl ⟨σ1, _, _, _, _, dp, dC, rfl, rfl, hin, fun h2 ↦ ?_, hinv, hpre.jpre tb hfin st.data rfl,
      hpre.jnew tb hfin hT _⟩)
    refine poolAt_pat (A := A) (hl.pool h2) (fun q h ↦ hk q (ha.rs.kept q h)) fun q hq ↦ ?_
    rcases hq with hq | hq | hq
    · have hp := hpre.pool_ds tb h2 hl hds ⟨h2, .inl hq⟩
      exact (hso q (hpre.pool_not_pat tb h2 (.inl hq))).trans (hp.2.2.2.2.2.trans hp.2.2.1)
    · have hp := hpre.pool_ds tb h2 hl hds ⟨h2, .inr (.inl hq)⟩
      exact (hso q (hpre.pool_not_pat tb h2 (.inr hq))).trans (hp.2.2.2.2.2.trans hp.2.2.1)
    · exact (hKd q (hpre.stat_krd tb hq) (hpre.pool_ne_it h2 (.inr (.inr hq)))).trans
        (ha.rs.keep q (hpre.stat_krd tb hq)).1
  · exact .inr (.inr hs)

/-- **The `XOR` table's dispatch's end, linked**: from the link before the first table at the
prologue's end memory `dS` (mapped where the entry is, the GOT slots in place, the tables' bytes the
entry's: `Todo`) and the dispatch's end (`XEnd`), `DLink`. -/
theorem xend_link {K0 : Nat} {dS : DataMem} {st : MachineState} (hl : Link rt S 0 A m0 A.σ0 dS)
    (hmap : ∀ q, (dS.get? q).isSome ↔ (m0.dmem.get? q).isSome) (hgs : GotSlots A.σ0 dS)
    (hT : Todo S 0 A m0 A.σ0 dS)
    (h : XEnd K0 rt S Sw Sd m0 A.σ0 dS A.F (A.Kd .xor) (A.Zd .xor) (A.Krd .xor) (A.Bd .xor) A.Q0
      (A.g .xor).start (ProHyp.tls0 A.F m0) A.sf A.tbk (A.g .xor).c0 (A.g .xor).cp0 (A.g .xor).hc0
      (A.g .xor).src (A.g .xor).bytes A.cell A.T A.w0 st) :
    DLink .xor K0 rt S Sw Sd A m0 A.σ0 dS st := by
  have hF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hsw : Sw ≤ S := (hpre.pub .xor).sw
  -- What `__tls_get_addr`'s call writes: the frame's words, the futex wake's stack, the runtime's
  -- and the unmapped, none of the bytes the resize keeps; below `F + 168`, the first two.
  have hx_ok : ∀ {σ1 : RtState} {σ' : RtState} {dC d2 : DataMem}, RsRt rt S m0 A.F (A.Krd .xor)
      (A.sf + BitVec.ofNat 64 Tbl.xor.H) σ1 dC → XCall A.F Sw σ1 σ' dC d2 →
      (∀ q, A.Krd .xor q → d2.get? q = dC.get? q) ∧
      ∀ q, (frameW .xor A.F q ∨ wakeSt A.F Sw q ∨ σ1.own q ∨ (dC.get? q).isNone) → low A.F S q →
        frameW .xor A.F q ∨ wakeSt A.F Sw q := fun {σ1 σ' dC d2} hrs hx ↦ by
    refine ⟨fun q hq ↦ hx.2.2.2 q fun hw ↦ ?_, fun q hw hlq ↦ ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := hrs.keep q hq
      rcases hw with h | h | h | h
      · exact hpre.krd_not_low .xor hq (frameW_low hF h)
      · exact hpre.krd_not_low .xor hq (wakeSt_low hF hsw h)
      · exact h3 h
      · exact isSome_not_isNone (by rw [h1]; exact h2) h
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h (hrs.lowOk q hlq).2.1
      · exact absurd h (isSome_not_isNone (hrs.lowOk q hlq).1)
  have hxw : ∀ {σ1 : RtState} {dC : DataMem} {q : BitVec 64},
      (frameW .xor A.F q ∨ wakeSt A.F Sw q ∨ σ1.own q ∨ (dC.get? q).isNone) →
      low A.F S q ∨ InRange A.it 1 q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T dC q) ∨ σ1.own q ∨
        (dC.get? q).isNone := fun hw ↦ by
    rcases hw with h | h | h | h
    · exact .inl (frameW_low hF h)
    · exact .inl (wakeSt_low hF hsw h)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  rcases h with ⟨σT, hv, dT, σ1, hc, cp, dp, dC, σ', d2, p, wp, hx, hrs, hc1, h2, hpool, hinv, hpw, hds⟩ |
    ⟨σT, hv, dT, σ1, hc, cp, dp, dC, σ', d2, hx, hrs, hin, hinv, hds⟩ | hs
  · -- `drain`'s call: the publication's pool is the run's.
    have ha := hds.ast
    obtain ⟨-, hxl⟩ := hx_ok ha.rs hx
    -- The pool's memory after the call: as at the entry.
    have hP2 : ∀ q, PoolMem A.p A.wp A.T m0.dmem q → d2.get? q = dC.get? q ∧ dC.get? q = m0.dmem.get? q :=
      fun q hq ↦
        have hp := hpre.pool_ds .xor h2 hl hds hq
        ⟨(XCall.keepLive ha.rs hF hsw hx hp.2.2.2.1 (hpre.pool_not_low h2 hq)).1, hp.2.2.2.2.2.trans hp.2.2.1⟩
    obtain ⟨rfl, rfl⟩ := hpre.pub_pool_eq .xor (hpre.pool h2).pool (fun q hq ↦ (hrs.keep q hq).1)
      (fun q hq ↦ (hP2 q ⟨h2, .inl hq⟩).1.trans (hP2 q ⟨h2, .inl hq⟩).2) hpool
    have hc1' := hc1
    obtain ⟨-, -, -, -, -, hrt, hfr, hit, hk, hso, -, -, -, -, harr, -⟩ := hc1'
    have hArr : ∀ q, InRange A.wp (workerBytes * A.T) q → d2.get? q = dC.get? q := fun q hq ↦
      (hP2 q ⟨h2, .inr (.inl hq)⟩).1
    have hfin : DFin rt S Sw A m0 .xor m0 dS A.σ0 (ProHyp.tls0 A.F m0) σT hv dT σ1 hc cp dp dC
        (fun q ↦ (frameW .xor A.F q ∨ wakeSt A.F Sw q ∨ σ1.own q ∨ (dC.get? q).isNone) ∨
          pubW .xor A.F Sw A.it A.p A.wp A.T d2 q) σ' st.data.dmem :=
      { link := hl
        gsL := hgs
        mapped := hmap
        arrE := fun _ _ _ ↦ rfl
        ds := hds
        tls := fun h ↦ absurd rfl h
        hσ := ⟨hx.1, hx.2.1⟩
        rt := hrt
        kept := fun q h ↦ hk q (hx.2.2.1 q h)
        same := fun q hq ↦ (hso q fun h ↦ hq (.inr h)).trans (hx.2.2.2 q fun h ↦ hq (.inl h))
        w := fun q hq ↦ by
          rcases hq with hw | h | h | h | h | h
          · exact hxw hw
          · exact .inl (frameW_low hF h)
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl ⟨h2, h2, .inl h⟩))
          · exact .inr (.inr (.inl ⟨h2, (poolMem_congr hArr q).mp (h.poolMem h2)⟩))
          · exact .inl (wakeSt_low hF hsw h)
        wLow := fun q hq hlq ↦ by
          rcases hq with hw | hw
          · exact hxl q hw hlq
          · exact hpw q hw hlq
        arr := fun _ q hq ↦ (harr q hq).trans (hArr q hq)
        pfr := hfr
        it := hit }
    exact .inl ⟨σ', _, _, _, _, dp, d2, rfl, rfl, h2, hc1, fun hk ↦ absurd hk (by decide), hpool, hinv,
      hpre.jpre .xor hfin st.data rfl, hpre.jnew .xor hfin hT _⟩
  · -- The inline path: the frame's words and `IN_TASK` written after the call.
    have ha := hds.ast
    obtain ⟨-, hxl⟩ := hx_ok ha.rs hx
    obtain ⟨-, -, hfr, hit, hk, hso⟩ := hin.2.2.1
    have hKd : ∀ q, A.Krd .xor q → q ≠ A.it → st.data.dmem.get? q = d2.get? q := fun q hq hne ↦
      hso q (hpre.krd_not_pat .xor hq hne)
    -- The pool's memory after the call: as at the entry.
    have hP2 : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T m0.dmem q →
        d2.get? q = dC.get? q ∧ dC.get? q = m0.dmem.get? q := fun h2 q hq ↦
      have hp := hpre.pool_ds .xor h2 hl hds hq
      ⟨(XCall.keepLive ha.rs hF hsw hx hp.2.2.2.1 (hpre.pool_not_low h2 hq)).1, hp.2.2.2.2.2.trans hp.2.2.1⟩
    have hfin : DFin rt S Sw A m0 .xor m0 dS A.σ0 (ProHyp.tls0 A.F m0) σT hv dT σ1 hc cp dp dC
        (fun q ↦ (frameW .xor A.F q ∨ wakeSt A.F Sw q ∨ σ1.own q ∨ (dC.get? q).isNone) ∨
          (frameW .xor A.F q ∨ InRange A.it 1 q ∨ False)) σ' st.data.dmem :=
      { link := hl
        gsL := hgs
        mapped := hmap
        arrE := fun _ _ _ ↦ rfl
        ds := hds
        tls := fun h ↦ absurd rfl h
        hσ := ⟨hx.1, hx.2.1⟩
        rt := hpre.rtAt_pat .xor hrs.rt hk hso (fun q hq ↦ (hrs.lowOk q hq).2.1)
          (hrs.keep _ (hpre.it_krd .xor)).2.2.1
        kept := fun q h ↦ hk q (hx.2.2.1 q h)
        same := fun q hq ↦ (hso q fun h ↦ hq (.inr h)).trans (hx.2.2.2 q fun h ↦ hq (.inl h))
        w := fun q hq ↦ by
          rcases hq with hw | h | h | h
          · exact hxw hw
          · exact .inl (frameW_low hF h)
          · exact .inr (.inl h)
          · exact h.elim
        wLow := fun q hq hlq ↦ by
          rcases hq with hw | h | h | h
          · exact hxl q hw hlq
          · exact .inl h
          · rw [eq_of_inRange_one h] at hlq; exact absurd hlq (hpre.krd_not_low .xor (hpre.it_krd .xor))
          · exact h.elim
        arr := fun h2 q hq ↦ (hso q (hpre.pool_not_pat .xor h2 (.inr hq))).trans (hP2 h2 q ⟨h2, .inr (.inl hq)⟩).1
        pfr := hfr
        it := hit }
    refine .inr (.inl ⟨σ', _, _, _, _, dp, d2, rfl, rfl, hin, fun h2 ↦ ?_, hinv,
      hpre.jpre .xor hfin st.data rfl, hpre.jnew .xor hfin hT _⟩)
    refine poolAt_pat (A := A) (hpre.pool h2).pool (fun q h ↦ hk q (hrs.kept q h)) fun q hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact (hso q (hpre.pool_not_pat .xor h2 (.inl hq))).trans
        ((hP2 h2 q ⟨h2, .inl hq⟩).1.trans (hP2 h2 q ⟨h2, .inl hq⟩).2)
    · exact (hso q (hpre.pool_not_pat .xor h2 (.inr hq))).trans
        ((hP2 h2 q ⟨h2, .inr (.inl hq)⟩).1.trans (hP2 h2 q ⟨h2, .inr (.inl hq)⟩).2)
    · exact (hKd q (hpre.stat_krd .xor hq) (hpre.pool_ne_it h2 (.inr (.inr hq)))).trans
        (hrs.keep q (hpre.stat_krd .xor hq)).1
  · exact .inr (.inr hs)

/-- Each table's bytes in no live block are bytes a table from it keeps. -/
theorem zK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q := fun t q hq ↦
  (hpre.thyp t).zKeep q ⟨t, Nat.le_refl _, hq⟩

/-- With two threads or more the workers' `SCRATCH` cells are apart from the GOT slots (`scratch`'s `LineOff`). -/
theorem cellsGot : 2 ≤ A.T → CellsGot A.T A.tbs A.off := fun h2 i hi ↦
  GotApart.of_bytes fun q hq ↦ ((hpre.scratch h2).2 i hi q (.inl hq)).2.2.2.2.2

end AppendPre

/-- **Table `tb`'s dispatch's end to its join's end** (`HJoin`), under `drain`'s contract and the
table's trampoline's: `hjoin_of` after `AppendPre.dend_link`. -/
theorem hjoin_spec (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off)
    (hjob : TblJob rt Sd A tb) : HJoin tb K0 rt S Sw Sd A m0 :=
  fun hpre _ _ _ hl hT he h ↦ hjoin_of tb hcode hdr hjob (hpre.pub tb).align hpre.zK
    hpre.cellsGot (hpre.c0_le tb) (hpre.dend_link tb hl hT he h)

/-- **The `XOR` table's dispatch's end to its join's end** (`HJoinX`), under `drain`'s contract and
the table's trampoline's: `hjoin_of` after `AppendPre.xend_link`. -/
theorem hjoinX_spec {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off)
    (hjob : TblJob rt Sd A .xor) : HJoinX K0 rt S Sw Sd A m0 :=
  fun hpre _ _ hl hmap hgs hT h ↦
    hjoin_of .xor hcode hdr hjob (hpre.pub .xor).align hpre.zK
      hpre.cellsGot (hpre.c0_le .xor) (hpre.xend_link hl hmap hgs hT h)

end

end

#guard_axioms AppendPre.jpre
#guard_axioms AppendPre.dend_link
#guard_axioms AppendPre.xend_link
#guard_axioms hjoin_spec
#guard_axioms hjoinX_spec

end ProverX64V3Clmul.Trace.Append
