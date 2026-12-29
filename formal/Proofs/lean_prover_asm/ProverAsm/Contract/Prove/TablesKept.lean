module

public import ProverAsm.Contract.Prove.ExecuteOnceShared
public import ProverAsm.Contract.Prove.ReadyStart
import ProverAsm.Heavy

/-!
# `TABLES` stays built over `execute_with`

`g_pow`'s `TABLES` is built by `start` (`Program::new`), before `cpu::prove`'s call. `ReadyState` says only that it is
built or not. `builtVocab V` is the same shared memory where it is built, and where none of its bytes is in a live
block.
`execute_once` writes none of these bytes (`tables_not_written`), so its contract for the pinned prover's names gives
the
one for these (`ExecuteOnceShared.built`). With it the walk of `cpu::prove` has `TablesBuilt` at `prove_execution`'s
call.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverX64V3Clmul.Hints (tableLabel tableBytes)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

public section

theorem tablesBuilt_same [Kraken.Labels] {d d' : DataMem} (h : TablesBuilt d)
    (hs : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d'.get? q = d.get? q) : TablesBuilt d' := by
  refine Eq.trans (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_) h
  have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  rw [e]
  exact hs _ (inRange_add (by omega))

end

@[expose] public section

/-- **The same shared memory with `TABLES` built**, its 56 bytes shared and in no live block. -/
def builtVocab [Kraken.Labels] (V : ExecVocab) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ TablesBuilt d ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6,
        tablesBuilt_same h.2.1 fun q hq ↦ h3 q (h.2.2 q hq).1,
        fun q hq ↦ ⟨(h.2.2 q hq).1, fun b hb hin ↦ (h6 b hb).elim (fun hb ↦ (h.2.2 q hq).2 b hb hin) fun hn ↦
          hn ⟨q, (h.2.2 q hq).1, hin⟩⟩⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

end

public section

section
variable [Kraken.Labels] {σ σ0 σs : RtState} {tb cell : BitVec 64} {off n unit : Nat} {R H : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 ms : MachineData} {d : DataMem} {q : BitVec 64}

/-- `TABLES` is of the shared statics. -/
theorem tables_shared (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hq : InRange (addrOf gPowTablesLabel) 56 q) :
    H q := by
  obtain ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, -, -, hH⟩ := h
  exact (hH q).mpr (.inl ((hH₁ q).mpr (.inr (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hq))))

/-- **`execute_with` writes no byte of `TABLES`**, where none is in a live block. -/
theorem tables_not_written (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0)
    (hq : InRange (addrOf gPowTablesLabel) 56 q) (hl : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ¬ (readyVocab tb cell off σs ms).writes σ d H q := by
  have ob : ∀ {a : Obj}, a.In proveImageAll → a ≠ .static (gPowTablesLabel, 56) → ¬ InRange (a.at tb).1 (a.at tb).2 q :=
    fun ha hn hx ↦ objs_off himg ha (b := .static (gPowTablesLabel, 56)) (by decide +kernel) hn hx hq
  have st : ∀ (l : Label × Nat), (Obj.static l).In proveImageAll → Obj.static l ≠ .static (gPowTablesLabel, 56) →
      ¬ InRange (addrOf l.1) l.2 q := fun l ha hn ↦ ob ha hn
  have cl : ∀ (l : Label × Nat), (Obj.cell l).In proveImageAll → ¬ InRange (tb + addrOf l.1) l.2 q := fun l ha ↦
    ob ha fun e ↦ Obj.noConfusion e
  have hss : ¬ StartStatic q := fun ⟨l, hl, hx⟩ ↦ by
    have hn : ∀ l ∈ startStatics, (Obj.static l).In proveImageAll ∧ Obj.static l ≠ .static (gPowTablesLabel, 56) := by
      decide +kernel
    exact st l (hn l hl).1 (hn l hl).2 hx
  have hstill : ∀ {d}, Still tb d q := .inr (.inl ⟨(gPowTablesLabel, 56), by decide +kernel, hq⟩)
  rintro ((⟨-, hp | hp⟩ | ⟨-, hp | hp | hp | ⟨line, hl1, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩) | ⟨-, hp⟩)
  · exact st (topologyLabel, 24) (by decide +kernel) (by decide +kernel) hp
  · obtain ⟨r, hr, hx⟩ := hp
    simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact st (envLockLabel, 12) (by decide +kernel) (by decide +kernel) hx
    · exact st (statxStateLabel, 1) (by decide +kernel) (by decide +kernel) hx
    · exact cl (keysDtpoffLabel, 24) (by decide +kernel) hx
    · exact st (hrkOsFunctions, 8) (by decide +kernel) (by decide +kernel) hx
    · exact st (hrkDevice, 8) (by decide +kernel) (by decide +kernel) hx
    · exact st (hrkAvail, 1) (by decide +kernel) (by decide +kernel) hx
    · exact st (hrkInsecure, 1) (by decide +kernel) (by decide +kernel) hx
  · exact st (poolLabel, 16) (by decide +kernel) (by decide +kernel) hp
  · obtain ⟨r, hr, hx⟩ := hp
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact st (spawnMinLabel, 8) (by decide +kernel) (by decide +kernel) hx
      · exact st (minStackDlsymLabel, 8) (by decide +kernel) (by decide +kernel) hx
      · exact st (envLockLabel, 12) (by decide +kernel) (by decide +kernel) hx
      · exact cl (spawnHooksDtpoffLabel, 16) (by decide +kernel) hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact hss ⟨l, hl, hx⟩
  · exact hss hp
  · rcases hp with hp | hp
    · unfold scratchCell at hp
      rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from himg.loader.scratch] at hp
      exact cl (scratchDtpoffLabel, scratchCellBytes) (by decide +kernel) hp
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hp
      exact hl _ ((hl1.1 0 Nat.one_pos).2.1 h0) hp
  · rcases hp with hp | hp | hp
    · exact (hn.2.2.2.2 q (.inl hp)).2 hstill
    · exact (lateMem_iff.mp hp).elim (fun hp ↦ (hn.2.2.2.2 q (.inr (.inr (.inr ⟨h2, hp⟩)))).2 hstill) hss
    · exact (hn.2.2.2.2 q (.inr (.inl hp))).2 hstill
  · exact st (tableLabel, tableBytes) (by decide +kernel) (by decide +kernel) hp

/-- **A call that writes and frees none of `TABLES`' bytes keeps it built.** -/
theorem SharedStep.built {V : ExecVocab} {rt : Runtime} {S : Nat} {σ' : RtState} {H' W : BitVec 64 → Prop}
    {Fd : HeapBlock → Prop} {m' : MachineData} (h : SharedStep V rt S σ σ' H H' W Fd m m')
    (hA : (builtVocab V).Sh.At σ m.dmem H) (hs : ∀ p, H p → ¬ scratchRet m S p)
    (hW : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ W q ∧ ¬ V.writes σ m.dmem H q ∧ H' q)
    (hF : ∀ b, Fd b → 0 < b.2 → b ∈ σ.live) : SharedStep (builtVocab V) rt S σ σ' H H' W Fd m m' := by
  have off : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ Source σ m Fd q := fun q hq hx ↦ by
    obtain ⟨h1, h2⟩ := hA.2.2 q hq
    obtain ⟨h3, h4, -⟩ := V.Sh.off hA.1 q h1
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact h4 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at h3
      cases h3
    · exact h2 b (hF b hb (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)) hx
  refine { h with
    state := ⟨h.state, tablesBuilt_same hA.2.1 fun q hq ↦ h.post.2.2.2.1 q ?_, fun q hq ↦
      ⟨(hW q hq).2.2, fun b hb hin ↦ ?_⟩⟩ }
  · rintro (hx | hx | (hx | hx | hx) | hx)
    · exact off q hq (.inl hx)
    · exact hs q (hA.2.2 q hq).1 (Nat.lt_of_lt_of_le hx (by omega))
    · exact (hW q hq).1 hx
    · exact (hW q hq).2.1 hx
    · exact off q hq (.inr (.inr hx))
    · exact off q hq (.inr (.inl hx))
  · rcases h.live b hb with hb | hs
    · exact (hA.2.2 q hq).2 b hb hin
    · obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact off _ hq (hs i hi)

/-- **The shared memory with `TABLES` built, at `cpu::prove`'s call.** -/
theorem SharedAt.built {S : Nat} {L : List (BitVec 64 × Nat)}
    (h : SharedAt (readyVocab tb cell off σs ms) S σ0 H L m0)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hb : TablesBuilt m0.dmem) :
    SharedAt (builtVocab (readyVocab tb cell off σs ms)) S σ0 H L m0 :=
  ⟨⟨h.1, hb, fun q hq ↦ ⟨tables_shared h.1 hq, ((himg.held.held (addrOf gPowTablesLabel, 56)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩))).2 q hq).2.1⟩⟩, h.2⟩

end

/-- **`execute_once`'s contract with `TABLES` built**, from the one for the pinned prover's names. `himg`: the image at
`cpu::prove`'s call. -/
theorem ExecuteOnceShared.built [Host] {Trace Block : Type} {PR : ProgramRepr} {Rel : OnceRel Trace Block}
    {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : ProverAsm.Statement.Input} {Z : BitVec 64 → Prop}
    {σ0 σs : RtState} {m0 ms : MachineData} {tb cell : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} (h : ExecuteOnceShared (readyVocab tb cell off σs ms) PR Rel XR rt S x Z σ0 m0)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) :
    ExecuteOnceShared (builtVocab (readyVocab tb cell off σs ms)) PR Rel XR rt S x Z σ0 m0 := by
  intro σ H program bl seg m hp
  refine (h σ H program bl seg m { hp with shared := ⟨hp.shared.1.1, hp.shared.2⟩ }).mono fun st ht ↦
    ht.imp_left fun ⟨a, b, σ', H', hS, rest⟩ ↦ ⟨a, b, σ', H', ?_, rest⟩
  refine hS.built hp.shared.1 (fun p hp' ↦ (hp.shared.2 p (.inl hp')).1) (fun q hq ↦ ?_) fun b hb h0 ↦ ?_
  · obtain ⟨h1, h2⟩ := hp.shared.1.2.2 q hq
    have ho := (hp.shared.2 q (.inl h1)).2
    refine ⟨?_, tables_not_written himg hq h2, tables_shared hS.state hq⟩
    rintro (hx | hx | ⟨b, hb, hx⟩)
    · exact ho (reg m .rdi, 296) (by simp [onceWr]) hx
    · exact ho (reg m .r9, 24) (by simp [onceWr]) hx
    · exact h2 b (hp.buf b hb).1 hx
  · exact hb.elim (fun hb ↦ (hp.buf b hb).1) fun hb ↦ ((readyVocab tb cell off σs ms).frees_held hp.shared.1.1 hb h0).1

end

#guard_axioms tables_not_written
#guard_axioms ExecuteOnceShared.built

end ProverAsm.Contract.Prove.EntryImage
