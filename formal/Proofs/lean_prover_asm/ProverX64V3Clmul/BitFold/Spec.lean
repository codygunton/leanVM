module

public import ProverX64V3Clmul.BitFold.NibFin
public import ProverAsm.Runtime.X64.CallRule
import Elf.X64.Sym.Cfg.RtPost
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `BitFold::new` on x86v3clmul meets its contract

- `tabs_run`, `nibs_run`: the runs between the calls of `malloc`, by the steps of any `Conf` that has the function's bytes: from the first
  `malloc`'s return to the cut `tabDone`, and from the second's to the function's return.
- `new_ends`: the run with its named stops. `new_spec`: placed anywhere, with the runtime's `malloc`, `memset` and `memcpy` meeting their contracts, `BitFold::new` returns as `NewPost`
  says or stops (`NewSpec`), at a panic for a row of another length or where a `malloc` failed: the two runs, with the calls taken by their contract (`MalAt.run`).
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)
open LeanVM.Parameters (E)

public section

variable [Host] {k : Nat} {c : Call} {K : X64.Conf} {B : BitVec 64 → Prop}

/-- **From the first `malloc`'s return to the end of the tables.** -/
theorem tabs_run (hp : Placed code k) (he : Entry c) (hI : InK K B c) (hset : X64.MemsetR K c.S) (hcpy : X64.MemcpyR K c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH alloc1 (Pa1 B c) g st (rtRel c.σ.own)) :
    Eventually K.tr (fun st' ↦ ClaimNull (nullCalls k) st' ∨ ∃ g', At2 k c.m0 frameSize (Out c) NoH tabDone (Pd c) g' st' (rtRel c.σ.own)) st := by
  refine loop (fun n st ↦ ∃ j g, j ≠ 0 ∧ j ≤ 5 ∧ n = μ c j g st.data ∧
      At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact B c j) g st (rtRel c.σ.own))
    (fun _ st ⟨j, g, h0, h5, hn, h⟩ ↦ ?_) ⟨1, g, by decide, by decide, rfl, hA⟩
  by_cases e : j = 5
  · subst e
    exact .done _ (.inl (.inr ⟨g, h⟩))
  suffices hG : Goal K B k (ClaimNull (nullCalls k)) c j g st from Eventually.monoR hG fun st' h' ↦
    h'.imp .inl fun ⟨j', g', ⟨h1, h2⟩, hA', hlt⟩ ↦ ⟨_, hn ▸ hlt, j', g', h1, h2.2 h5, rfl, hA'⟩
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact alloc1_step hp he hI hset h
  · exact zeroed_step hp he hI h
  · exact tab_step hp he hI hcpy h
  · exact copied_step hp he hI hset h

/-- **From the second `malloc`'s return to the function's.** -/
theorem nibs_run (hp : Placed code k) (he : Entry c) (hI : InK K B c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) NoH alloc2 (Pa2 B c) g st (rtRel c.σ.own)) :
    Eventually K.tr (fun st' ↦ Ret c st' ∨ ClaimNull (nullCalls k) st') st := by
  refine eventually_trans _ _ _ _ (alloc2_step hp he hI hA) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨j, g1, ⟨-, h1⟩, hA1, -⟩
  · exact .done _ (.inr h1)
  have h6 : ¬ j ≤ 5 := fun h ↦ absurd (h1.1 h) (by decide)
  refine loop (fun n st ↦ ∃ j g, ¬ j ≤ 5 ∧ n = μ c j g st.data ∧
      At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact B c j) g st (rtRel c.σ.own))
    (fun _ st ⟨j, g, h6, hn, h⟩ ↦ ?_) ⟨j, g1, h6, rfl, hA1⟩
  suffices hG : Goal K B k (fun st' ↦ Ret c st' ∨ ClaimNull (nullCalls k) st') c j g st from Eventually.monoR hG fun st' h' ↦
    h'.imp_right fun ⟨j', g', ⟨_, h2⟩, hA', hlt⟩ ↦ ⟨_, hn ▸ hlt, j', g', fun h ↦ h6 (h2.1 h), rfl, hA'⟩
  obtain rfl | ⟨i, rfl⟩ : j = 6 ∨ ∃ i, j = i + 7 := by
    rcases Nat.lt_or_ge j 7 with h | h
    · exact .inl (by omega)
    · exact .inr ⟨j - 7, by omega⟩
  · exact Eventually.monoR (alloc2_step hp he hI h) fun _ h ↦ h.imp_left .inr
  · refine Eventually.monoR (nib_step hp he hI (B := B) h) fun st' h' ↦ h'.imp .inl fun ⟨j', g', ⟨h1, h2⟩, h3⟩ ↦ ⟨j', g', ⟨h1, fun h ↦ ?_, fun h ↦ ?_⟩, h3⟩
    · exact absurd (h2.1 h) (by decide)
    · omega

/-- **`malloc` runs by its contract**, the runtime's state being the real one. -/
theorem MalAt.run (he : Entry c) (hr : c.real) (ht : c.tie = fun _ bl ↦ ∀ b ∈ bl, b.1.toNat % 8 = 0) (hmal : MallocSpec c.rt c.S) {σ' : RtState} {bl : List (BitVec 64 × Nat)} {n : Nat} {st : MachineState}
    (h : MalAt c σ' bl n st) (h8 : 8 ≤ n) : Eventually (step1 Host.exe) (MalRet c σ' bl n st) st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨hpc, hsp, hn, hpos, hdf, hrt, hk⟩ := h
  simp only at hpc
  subst hpc
  refine (hmal σ' m ⟨he.rtPre_call hr hrt hsp hk, by rw [hn]; exact hpos, he.rule hsp hdf⟩).mono fun st2 ⟨h1, h2, ⟨σ'', hal⟩, hdf2⟩ ↦ ?_
  rw [hn] at hal
  refine ⟨h1, h2, hdf2, .of hal.1, σ'', ?_⟩
  have ho : ∀ b ∈ bl, b.1.toNat % 8 = 0 := by
    have := hrt.tie
    rwa [ht] at this
  rcases hal.2 with ⟨h0, hlive, hr⟩ | ⟨h0, hH, hg, hlive⟩
  · exact .inl ⟨h0, RtNow.same hrt hk hal.1 hlive (by rw [ht]; exact ho), hr⟩
  · exact .inr ⟨h0, RtNow.alloc he hrt hk hal.1 hH hlive (by rw [ht]; exact fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ hg 3 (by decide) h8) (ho b))⟩

/-- **`BitFold::new`'s run and its named stops**: a panic for a row that is not of one of the lengths `chunkCounts`, or one of the two `malloc`s that
failed (`nullCalls`).-/
theorem new_ends_out (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S) (hset : MemsetSpec rt S) (hcpy : MemcpySpec rt S) {σ : RtState}
    {ws : List E} {m0 : MachineData} (hpre : NewPre rt S σ ws m0) : Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NewOut rt S σ ws m0 st.data) ∨
      (AtStop st ∧ ¬ (ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ chunkCounts)) ∨ ClaimNull (nullCalls k) st) ⟨m0, Kraken.label! newLabel⟩ := by
  let c : Call := ⟨True, fun _ bl ↦ ∀ b ∈ bl, b.1.toNat % 8 = 0, rt, S, σ, ws, m0⟩
  have he : Entry c := Entry.of hpre
  have hinv0 : rt.Inv σ m0.dmem := hpre.1.2.1
  have hfree : ∀ {σ' : RtState} {d : DataMem} {q : BitVec 64}, rt.Inv σ' d → ¬ σ'.own q → ∀ b, ¬ rt.Fixes q b := fun hi hn b hb ↦ hn (hb _ _ hi).1
  have hI : InK (X64.Conf.fix rt) (fun q ↦ ∀ b, ¬ rt.Fixes q b) c :=
    ⟨fun q hq ↦ ⟨trivial, hfree hinv0 (hpre.1.2.2.2.1 q hq)⟩, fun q hq ↦ ⟨trivial, hfree hinv0 (by
        have := hpre.2.2.2.2.2.2.2.1.2.2 _ hq
        unfold ProverAsm.Statement.Commit.off at this
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this)⟩,
      fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ h ↦ ⟨trivial, h⟩⟩
  -- After a call of `malloc` the fixed bytes are in place, and none of them is in the block handed out.
  have key : ∀ {σ' : RtState} {bl : List (BitVec 64 × Nat)} {n : Nat} {st st' : MachineState}, MalRet c σ' bl n st st' →
      rt.DataOk (fun _ ↦ False) st'.data.dmem ∧ (reg st'.data .rax ≠ 0 → ∀ q, InRange (reg st'.data .rax) n q → ∀ b, ¬ rt.Fixes q b) := fun {σ1 bl n st st2} h ↦ by
    obtain ⟨-, -, -, -, σ2, hc⟩ := h
    have hi : RtAt rt σ2 st2.data.dmem := by rcases hc with ⟨_, h, -⟩ | ⟨_, h⟩ <;> exact h.at' trivial
    refine ⟨.of_inv hi.1 fun _ h ↦ h.elim, fun hne q hq ↦ ?_⟩
    rcases hc with ⟨h0, _⟩ | ⟨_, h⟩
    · exact absurd h0 hne
    · have := hi.2.1.1 _ (by rw [h.live]; exact List.mem_cons_self) _ hq
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact hfree hi.1 this
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  refine Eventually.bind (X64.Conf.fix_run (entry_call hp he hI (entry_at he fun _ h ↦ (nomatch h))) (.of_inv hinv0 fun _ h ↦ h.elim)) fun st1 ⟨h1, _⟩ ↦ ?_
  rcases h1 with h1 | ⟨hM, hB⟩
  · exact .done _ (.inr (.inl h1))
  refine Eventually.bind (hM.run he trivial rfl hmal (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right tableBytes (Nat.pos_of_mul_pos_left hM.pos)))) fun st2 h2 ↦ ?_
  obtain ⟨g2, hA2⟩ := hB _ st2 h2 (key h2).2
  refine Eventually.bind (X64.Conf.fix_run (tabs_run hp he hI hset.toCallR hcpy.toCallR hA2) (key h2).1) fun st3 ⟨h3, hd3⟩ ↦ ?_
  rcases h3 with h3 | ⟨g3, hA3⟩
  · exact .done _ (.inr (.inr h3))
  refine Eventually.bind (X64.Conf.fix_run (tabDone_call hp he hI hA3) hd3) fun st4 ⟨⟨σ', hM4, hB4⟩, _⟩ ↦ ?_
  refine Eventually.bind (hM4.run he trivial rfl hmal (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right entryBytes (Nat.pos_of_mul_pos_left hM4.pos)))) fun st5 h5 ↦ ?_
  obtain ⟨g5, hA5⟩ := hB4 _ st5 h5 (key h5).2
  exact (X64.Conf.fix_run (nibs_run hp he hI hA5) (key h5).1).monoR fun st h ↦ h.1.imp (fun h ↦ h.out trivial fun _ _ h ↦ h) .inr

/-- The same with the shorter result. -/
theorem new_ends (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S) (hset : MemsetSpec rt S) (hcpy : MemcpySpec rt S) {σ : RtState}
    {ws : List E} {m0 : MachineData} (hpre : NewPre rt S σ ws m0) : Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NewPost rt S σ ws m0 st.data) ∨
      (AtStop st ∧ ¬ (ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ chunkCounts)) ∨ ClaimNull (nullCalls k) st) ⟨m0, Kraken.label! newLabel⟩ :=
  (new_ends_out hp hmal hset hcpy hpre).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.post⟩

/-- **`BitFold::new` meets its contract**, the runtime's `malloc`, `memset` and `memcpy` meeting theirs. -/
theorem new_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hset : MemsetSpec rt S) (hcpy : MemcpySpec rt S) : NewSpec rt S := fun _ _ _ hpre ↦
  (new_ends hp hmal hset hcpy hpre).mono fun _ h ↦ h.imp_right fun h ↦ h.elim And.left fun h ↦ (h.alloc nullCalls_exits).atStop

end

end ProverX64V3Clmul.BitFold
