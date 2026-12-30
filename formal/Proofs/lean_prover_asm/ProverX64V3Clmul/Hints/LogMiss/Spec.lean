module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.LogMiss.Insert

/-!
# `GPow::log_miss` meets `LogMissSpec`

`log_miss_spec`: from the contracts of its callees, `GPow::find` (`FindSpec`), `GPow::extend`
(`ExtendAbort`) and `Index::insert` (`InsertAllocSpec`), `GPow::log_miss` on the pinned build meets its
contract. The run: the entry and the call of `find` (`entry`, `callFind`), its flag (`flag`); on
`None` the return with EAX `0`; on `Some k`, `grow_to(k)` (`grow`), `pow(k)` (`pow4`), the probe of
`index` (`probe`), the insertion if `g^k` is missed (`callInsert`), EAX `1` (`step14`), and the
return (`exit15`). `Carry.post` gives the postcondition.

`logMiss_note`: the table `note k` leaves, as the run computes it (`growTo`, then `index.insert` if
`g^k` is not announced).
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-! ## The model -/

/-- `note k` on a table, `g^k` covered after `growTo` and missed by the index: the index with
`g^k` at `k`. -/
theorem note_miss {t : GPow} {kk : Nat} {x : K} (hx : (t.growTo kk).pow kk = x)
    (hf : (t.growTo kk).index.find x = none) :
    t.note kk = { t.growTo kk with index := (t.growTo kk).index.insert x kk } := by
  rw [GPow.note.eq_1]
  simp only [hx, hf, Option.isNone_none, ↓reduceIte]

/-- `note k`, `g^k` already in the index: the table `growTo k`. -/
theorem note_found {t : GPow} {kk : Nat} {x : K} (hx : (t.growTo kk).pow kk = x)
    (hf : ((t.growTo kk).index.find x).isSome) : t.note kk = t.growTo kk := by
  rw [GPow.note.eq_1]
  have : ((t.growTo kk).index.find x).isNone = false := by
    cases h : (t.growTo kk).index.find x <;> simp_all
  simp only [hx, this, Bool.false_eq_true, ↓reduceIte]

/-! ## The contract -/

variable [Host] {k : Nat}

/-- **`GPow::log_miss` meets its contract** (`LogMissSpec`), from `find`'s, `extend`'s and
`insert`'s, for `48 ≤ S` (`insert`'s own calls). -/
theorem log_miss_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat} (hS : 48 ≤ S)
    (hfind : FindSpec rt (S + 32)) (hext : ExtendAbort rt S) (hins : InsertAllocSpec rt (S + 32)) :
    LogMissSpec rt (S + extendFrame) := by
  rintro σ h t tb m0 ⟨hpre, hbnd, htab, htoff, hvt, hvoff, hct, hofft, htbstk⟩
  set c : Call := ⟨rt, S, σ, h, t, tb, m0⟩ with hc
  have C : Ctx c := ⟨hpre, hbnd, htab, htoff, hvt, hvoff, hct, hofft, htbstk, hS⟩
  have hstop : ∀ st, AllocAbort st → (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (let r := t.logMiss ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat
      ∃ σ' h' tb', GPowPost rt (S + extendFrame + logMissFrame) σ σ' (reg m0 .rdi) h h' t r.2
        (TableMem tb') tb tb' m0 st.data ∧ DlogTableAt σ' st.data.dmem tb' ∧ TableStep tb tb' ∧
        OffTable tb' ((reg m0 .rdi, gpowBytes) :: h'.blocks r.2) ∧ OptU32 st.data r.1)) ∨
        AllocAbort st) st := fun st h ↦ .inr h
  -- The return, from `b15` with the table `t'` and the result `r` in EAX:EDX.
  have hret : ∀ σ' h' t' tb' st, AtT k c σ' h' t' tb' b15Offset st →
      t' = (c.t0.logMiss c.x c.bound).2 → OptU32 st.data (c.t0.logMiss c.x c.bound).1 →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        (let r := t.logMiss ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat
        ∃ σ' h' tb', GPowPost rt (S + extendFrame + logMissFrame) σ σ' (reg m0 .rdi) h h' t r.2
          (TableMem tb') tb tb' m0 st.data ∧ DlogTableAt σ' st.data.dmem tb' ∧ TableStep tb tb' ∧
          OffTable tb' ((reg m0 .rdi, gpowBytes) :: h'.blocks r.2) ∧ OptU32 st.data r.1)) ∨
          AllocAbort st) st := by
    intro σ' h' t' tb' st hat ht' hopt
    subst ht'
    refine exit15 hp hdk C hat fun st' hpc' hrsp' hs hd hdf hrax hrdx ↦ .done _ (.inl ⟨hpc', hrsp',
      σ', h', tb', ?_, ?_, hat.cr.step, hat.cr.offt, ?_⟩)
    · exact (hat.cr.frameWrite C (W := fun _ ↦ False) (fun _ h ↦ by rw [hd]; exact h)
        (fun q _ ↦ by rw [hd]) (fun _ h ↦ h.elim) (hd ▸ hat.cr.pu)).post hdf hs
    · rw [hd]; exact hat.cr.tab
    · exact ⟨by rw [hrax]; exact hopt.1, fun v hv ↦ by rw [hrdx]; exact hopt.2 v hv⟩
  have hinv := C.inv0
  refine entry hp hdk C fun st hpc hret1 hrsp hrdi hrsi hrdx hrbx hr12 hr13 hdf cr _ hag ↦ ?_
  refine callFind C hfind hstop hpc hret1 hrsp hrdi hrsi hrdx hrbx hr12 hr13 hdf cr hag
    fun st1 σ1 tb1 hat1 hopt1 ↦ ?_
  refine flag hp hdk C hat1 hopt1 (fun st2 hat2 hnone hrax0 ↦ ?_) fun v hv st2 hat2 hdx ↦ ?_
  · -- `None`: the table unchanged, EAX `0`.
    have hr : c.t0.logMiss c.x c.bound = (none, c.t0) := by
      rw [GPow.logMiss.eq_1, hnone, Option.elim_none]
    refine hret σ1 c.h0 c.t0 tb1 st2 hat2.tail (by rw [hr]) ?_
    rw [hr]
    exact ⟨by rw [hrax0]; rfl, fun _ h ↦ absurd h (by simp)⟩
  · -- `Some v`.
    obtain ⟨hvb, hgv⟩ := (hinv.findBelow c.x hbnd v).mp hv
    have hvm : v < maxIndex := Nat.lt_of_lt_of_le hvb hbnd
    have hv32 : v < 2 ^ 32 := by rw [maxIndex] at hvm; omega
    have hr : c.t0.logMiss c.x c.bound = (some v, c.t0.note v) := by
      rw [GPow.logMiss.eq_1, hv, Option.elim_some]
    obtain ⟨hinvg, hcovg, -, -⟩ := hinv.growTo hvm
    rw [GPow.covers_iff] at hcovg
    refine grow hp hdk C hext hstop hvm hat2 hdx fun st3 σ3 h3 hat3 h14 h15 hdx3 ↦ ?_
    refine pow4 hp hdk C hcovg hat3 h14 h15 fun st4 y hat4 hky hrsi4 hrdi4 hrcx4 hr84 hr94 hrdx4 ↦ ?_
    have hpow : (c.t0.growTo v).pow v = g ^ v := hinvg.pow_eq ((GPow.covers_iff _ _).mpr hcovg)
    have hky' : FindProof.kOf y = g ^ v := hky.trans hpow
    refine probe hp hdk C hat4 ⟨hrsi4, hrcx4, rfl⟩ hrdi4 hr84 hr94
      (fun st5 hat5 P5 hmiss ↦ ?_) fun st5 hat5 hrdx5 hfound ↦ ?_
    · -- Missed: the insertion.
      have hnote := note_miss (kk := v) hpow (hky' ▸ hmiss)
      have hinvn : (c.t0.note v).Inv := (hinv.note hvm).1
      rw [hnote, ← hky'] at hinvn
      refine callInsert hp hdk C hins hstop hat5 P5 (by rw [hky']; exact ProverAsm.Model.Hints.gpow_ne_zero v) hmiss
        (by rw [hrdx4]; exact hdx3) hv32 hinvn fun st6 σ6 hi hat6 hdx6 ↦ ?_
      refine step14 hp hdk C hat6 fun st7 hat7 hrax7 hrdx7 ↦ ?_
      refine hret _ _ _ _ st7 hat7 (by rw [hr, hnote, hky']) ?_
      rw [hr]
      exact ⟨by rw [hrax7]; rfl, fun w hw ↦ by
        obtain rfl : v = w := Option.some.inj hw
        rw [hrdx7]; exact hdx6⟩
    · -- Found: the table `growTo v`.
      have hnote := note_found (kk := v) hpow (hky' ▸ hfound)
      refine step14 hp hdk C hat5.tail fun st7 hat7 hrax7 hrdx7 ↦ ?_
      refine hret _ _ _ _ st7 hat7 (by rw [hr, hnote]) ?_
      rw [hr]
      exact ⟨by rw [hrax7]; rfl, fun w hw ↦ by
        obtain rfl : v = w := Option.some.inj hw
        rw [hrdx7, hrdx5, hrdx4]; exact hdx3⟩

end

#guard_axioms ProverX64V3Clmul.Hints.LogMissProof.log_miss_spec

end ProverX64V3Clmul.Hints.LogMissProof
