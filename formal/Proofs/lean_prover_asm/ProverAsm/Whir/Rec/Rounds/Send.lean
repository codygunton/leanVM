module

public import ProverAsm.Whir.Rec.Rounds.Fold
public import ProverAsm.Whir.Rec.Kit.Scalar
import ProverAsm.Whir.Rec.Kit.Duplex
import ProverAsm.Whir.Rec.Grind.Model
import ProverAsm.Transcript.X64Tier.Draw
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A round of a level: the message and the challenge (x86-64)

- `RoundBase.grow`: a point of a round after a call that adds to the proof.
- `round_send`: from the start of a round (directive 2303) each run comes to directive 2377, with the round's message sent and its challenge drawn, or stops at a refused allocation inside `add_scalar`.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Transcript (Holds ProverState holds_observe holds_sample)
open ProverAsm.Model.Whir.Recursive (LevelState msgSum)
open ProverAsm.Statement.TranscriptTier (AddScalarPre AddScalarPost addScalarSym addScalarStack duplexSym DuplexSpec duplexStack)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **`add_scalar`**, its one end besides the return a refused allocation, for a proof shorter than `2 ^ 61` bytes. -/
def AddScalarAbortSpec [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ σ sp proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym) (AddScalarPre rt Sr σ sp proof openings h x) (AddScalarPost rt Sr σ sp proof openings h x)

end

public section

theorem oneL : OneRegion atL recFrame 8 := ⟨rfl, rfl, rfl, ⟨[3136], rfl, by decide⟩, rfl, rfl, by decide⟩
theorem oneT : OneRegion atT recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

theorem callee_scalar : addScalarSym ∈ recCallees := by decide +kernel

/-- Nothing waits after an `observe` where nothing waited. -/
theorem scalar_ground (ps : ProverState) (x : E) : (ps.addScalar keccakF1600 x).fs.ground = ps.fs.ground := by
  rw [ProverAsm.Model.Transcript.addScalar_fs]
  simp only [ProverAsm.Model.Transcript.FsState.observe, ProverAsm.Model.Transcript.FsState.absorb]
  split
  · simp only [ProverAsm.Model.Transcript.FsState.duplex]
  · rfl

/-- The held blocks where one block of `old` is replaced by those of `new`. -/
theorem regrown {α : Type} {X old new rest own' : List α} (h : (X ++ (old ++ rest)).Nodup) (hm : ∀ b, b ∈ own' ↔ (b ∈ X ++ (old ++ rest) ∧ b ∉ old) ∨ b ∈ new) (hn : new.Nodup)
    (hd : ∀ b ∈ new, b ∈ X ++ (old ++ rest) → b ∈ old) : (∀ b ∈ X ++ (new ++ rest), b ∈ own') ∧ (X ++ (new ++ rest)).Nodup := by
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp h
  obtain ⟨h4, h5, h6⟩ := List.nodup_append.mp h2
  have hX : ∀ b ∈ X, b ∉ old := fun b hb ho ↦ h3 b hb b (List.mem_append_left _ ho) rfl
  have hR : ∀ b ∈ rest, b ∉ old := fun b hb ho ↦ h6 b ho b hb rfl
  refine ⟨fun b hb ↦ (hm b).mpr ?_, List.nodup_append.mpr ⟨h1, List.nodup_append.mpr ⟨hn, h5, fun b hb c hc e ↦ ?_⟩, fun b hb c hc e ↦ ?_⟩⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inl ⟨List.mem_append_left _ hb, hX b hb⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inr hb
      · exact .inl ⟨List.mem_append_right _ (List.mem_append_right _ hb), hR b hb⟩
  · subst e
    exact hR b hc (hd b hb (List.mem_append_right _ (List.mem_append_right _ hc)))
  · subst e
    rcases List.mem_append.mp hc with hc | hc
    · exact hX b hb (hd b hc (List.mem_append_left _ hb))
    · exact h3 b hb b (List.mem_append_right _ hc) rfl

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {mid : List (BitVec 64 × Nat)} {rb : BitVec 64} {k j : Nat} {before : LevelState} {s0 st : MachineState}

/-- **A point of a round after a call that adds to the proof.** -/
theorem RoundBase.grow {m m' : MachineData} {P : List (BitVec 64 × Nat)} {ps ps' : ProverState} {c : Nat} {rs : List E} {σ1 : RtState} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp sp' : Sponge} {n : Nat}
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb (recFrame + 8) P ps c rs σ1 lines pb sp m)
    (hn : n + (recFrame + 8) ≤ S) (hne : ps'.proof ≠ []) (ho : ps'.openings = ps.openings) (hh : Holds ps'.fs sp') (hrdi : reg m .rdi = a.ps) (hrs : rs.length ≤ 4)
    (hpost : ProverAsm.Statement.TranscriptTier.ProofGrown rt n σ1 (reg m .rdi) (ProverAsm.Whir.Rec.heapOf pb) (fun _ ↦ False) sp' ps'.proof ps.openings m m') (hsp : rspOf m' = rspOf m + 8#64) :
    ∃ σ2 pb', RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame P ps' c rs σ2 lines pb' sp' m' ∧ FrSame m0 recFrame (recFrame + 8 + 8) [] m.dmem m'.dmem ∧ OwnSame (P ++ (rb, 96) :: mid) m.dmem m'.dmem ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ2, v, hk2, hf2, hs2, hsv2, hbl2, hst2⟩ := grown_back H hAr h.kept (by omega) hn h.state (fun b hb ↦ by simp [hb]) hne hrdi hpost (ProverAsm.Whir.Rec.OpenLater.rsp_ret h.kept.rsp hsp)
  obtain ⟨rest, hsp1, -⟩ := blocks_split h.state
  set old := (ProverAsm.Whir.Rec.hdrOf pb.proof).block 1 with hold
  have hnd := own_nodup h.kept.own h.kept.la
  have hnd2 := own_nodup hk2.own hk2.la
  obtain ⟨-, n2, n3⟩ := List.nodup_append.mp hnd2
  rw [hsp1, List.drop_left] at hbl2
  have e1 : P ++ (rb, 96) :: (mid ++ pb.blocks) = (P ++ (rb, 96) :: mid) ++ (old ++ rest) := by rw [hsp1]; simp
  have e2 : P ++ (rb, 96) :: (mid ++ (ProverAsm.Whir.Rec.withProof pb v).blocks) = (P ++ (rb, 96) :: mid) ++ (v.block 1 ++ rest) := by rw [hbl2]; simp
  rw [e1] at hnd
  obtain ⟨r1, r2⟩ := regrown (own' := without (P ++ (rb, 96) :: (mid ++ pb.blocks)) old ++ v.block 1) hnd (fun b ↦ by rw [List.mem_append, mem_without, e1]) n2 (fun b hb hb' ↦ by
    by_contra hc
    exact n3 b (mem_without.mpr ⟨e1 ▸ hb', hc⟩) b hb rfl)
  have hk2' := kept_sub (own' := P ++ (rb, 96) :: (mid ++ (ProverAsm.Whir.Rec.withProof pb v).blocks)) hk2 (fun b hb ↦ r1 b (e2 ▸ hb)) (e2 ▸ r2)
  have hX : OwnSame (P ++ (rb, 96) :: mid) m.dmem m'.dmem := hs2.sub fun b hb ↦ mem_without.mpr ⟨by rw [e1]; exact List.mem_append_left _ hb, fun hc ↦ (List.nodup_append.mp hnd).2.2 b hb b (List.mem_append_left _ hc) rfl⟩
  have e136 := hf2.fr (o := 136) (n := 24) (by decide) (by decide)
  refine ⟨σ2, _, ⟨hk2', (h.frame.trans (hf2.mono (L' := wroteR) (by decide))).mono (by decide), h.os.trans (hX.sub fun b hb ↦ by simp [hb]), hh, ho ▸ hst2, ⟨⟨e136.vec h.rs.1.1, ?_⟩, (e136.mono (by decide)).usize h.rs.2⟩,
    hf2.frWord h.neg (by decide) (by decide), (hsv2 .r12 rfl).trans h.r12, (hsv2 .r15 rfl).trans h.r15⟩, hf2, hX, hsv2⟩
  exact (Eqs.ofOwn hX (.inr ⟨(rb, 96), by simp, rfl, by show 24 * rs.length ≤ 96; omega⟩)).es h.rs.1.2

/-- **The challenge**: from both scalars sent (directive 2327), where no challenge of a `grind` waits. -/
theorem draw_rest (hp : Placed recCode k) (hdup : DuplexSpec) (hSd : duplexStack + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) {ps2 : ProverState} {σ1 : RtState} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {pp pw : BitVec 64} {np nw : Nat} {P0 W0 : Array E} {n : Nat}
    (hB : RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pp, np), (pw, nw)] ps2 (j + 1) (roundIter keccakF1600 before j).rs σ1 lines pb sp st.data) (hT : Tabs m0 n pp pw P0 W0 st.data)
    (hnw : 24 * n ≤ np ∧ 24 * n ≤ nw) (hrs4 : (roundIter keccakF1600 before j).rs.length ≤ 4) (hg : ps2.fs.ground = none)
    (hps : ps2 = ((roundIter keccakF1600 before j).ps.addScalar keccakF1600 (msgSum (roundIter keccakF1600 before j).p (roundIter keccakF1600 before j).w).u0).addScalar keccakF1600
      (msgSum (roundIter keccakF1600 before j).p (roundIter keccakF1600 before j).w).u2)
    (hpc : st.pc = Host.addrOf (k + 2327)) (hbx : reg st.data .rbx = a.ps) (h13 : reg st.data .r13 = fr m0 3136) (h14 : (reg st.data .r14).toNat = n) (hr : Reaches s0 st) {R : MachineState → Prop} :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2377) ∧ ∃ σ' lines pb sp pp pw np nw, (24 * n ≤ np ∧ 24 * n ≤ nw) ∧
      RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pp, np), (pw, nw)] (roundIter keccakF1600 before (j + 1)).ps (j + 1) (roundIter keccakF1600 before j).rs σ' lines pb sp st'.data ∧
      Tabs m0 n pp pw P0 W0 st'.data ∧ BytesAt st'.data.dmem (fr m0 752) (roundR before j).toBytes ∧ reg st'.data .r13 = fr m0 3136 ∧ (reg st'.data .r14).toNat = n) ∨ R st') st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hsg : sp.ground = none := hB.holds.ground.symm.trans hg
  have hpw : NoWrap a.ps 288 := (H.regs _ List.mem_cons_self).1.1
  have hz := ProverAsm.Transcript.X64Tier.FsAt.tag_zero (show ProverAsm.Statement.TranscriptTier.FsAt st.data.dmem a.ps sp from hB.state.1) hsg
  have hzw : WordAt st.data.dmem a.ps 8 0 := ⟨fun i hi ↦ by rw [hz i hi]; rfl, by
    unfold wordOf
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    show ((st.data.dmem.get? (a.ps + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i = 0
    rw [hz i (List.mem_range.mp hi), Option.getD_some]
    exact Nat.zero_mul _⟩
  have hEx : Extra S m0 st.data [(a.ps, 288)] := by
    refine ⟨fun r hr' ↦ ?_, fun r hr' q hq hs ↦ ?_, List.pairwise_singleton _ _⟩
    · obtain rfl := List.mem_singleton.mp hr'
      refine ⟨fun i hi ↦ ?_, hpw, Nat.succ_pos 287⟩
      obtain ⟨freed, hf, -, hK⟩ := hB.kept.run
      have hq : InRange a.ps proverStateBytes (a.ps + BitVec.ofNat 64 i) := inRange_lt' hi
      exact hK _ (fun hx ↦ hx.elim (H.ps_rt hq).2 fun ⟨r, hr, hin⟩ ↦ H.ps_blocks hq ⟨r, hf r hr, hin⟩) (H.psMap i hi)
    · obtain rfl := List.mem_singleton.mp hr'
      exact H.stk_blocks hs ⟨_, List.mem_cons_self, hq⟩
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps]
  have hA : WideAt m0 recFrame [(a.ps, 288)] atU g := rfl
  have b1 : ∀ {d : MachineData}, (atU.envAt k g d).base 1 = a.ps := fun {d} ↦ wide_base' (i := 0) (r := (a.ps, 288)) hA rfl
  have p1 : ∀ {d : MachineData}, (NativeRustcX64.Sym.ptr 1 0).eval (atU.envAt k g d) = a.ps := fun {d} ↦ by
    show (atU.envAt k g d).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨okU1, okU⟩ := wU_ok
  refine wide_walk H hB.kept hS8 hp wU hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · simp only [atU, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine hB.kept.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact hbx.trans p1.symm
  · obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, ?_⟩
    show WordAt _ ((atU.envAt k g st.data).base 1 + BitVec.ofNat 64 0) 8 0
    rw [b1, show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _]
    exact hzw
  obtain ⟨hk5, hf5, hx5⟩ := wide_leaf (f' := recFrame + 8) (o := 0) H hAr hB.kept (by omega) hS8 hA hEx hl5 (rgv (al okU 0 rfl)) (by omega) okU1 (fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨0, (a.ps, 288), rfl, rfl, (show 8 ≤ 288 by decide), fun q hq ↦ .inl hq⟩)
  have hkeep : ∀ q, ¬ scratchRet m0 S q → ¬ (a.ps.toNat + 0 ≤ q.toNat ∧ q.toNat < a.ps.toNat + 8) → st5.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ hx5 q h1 fun p hp' i r e hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · cases e
    · obtain rfl : i = 0 := by simpa using e.symm
      cases hi
      exact h2
  have hz5 : WordAt st5.data.dmem (a.ps + BitVec.ofNat 64 0) 8 (0 : BitVec 64).toNat := wide_word (i := 0) (r := (a.ps, 288)) hA hl5 (al okU 7 rfl) rfl
  rw [show a.ps + BitVec.ofNat 64 0 = a.ps from BitVec.add_zero _] at hz5
  have hs5 : OwnSame ((a.ps, proverStateBytes) :: ([(pp, np), (pw, nw)] ++ (rb, 96) :: (mid ++ pb.blocks))) st.data.dmem st5.data.dmem := fun b hb q hq ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · by_cases hlt : q.toNat < a.ps.toNat + 8
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        have hi' : i < 288 := hi
        rw [show (a.ps + BitVec.ofNat 64 i).toNat = a.ps.toNat + i from toNat_add_ofNat _ _ (by unfold NoWrap at hpw; omega)] at hlt
        have e1 := known_word (d := st5.data) hz5 (i := i) (by omega)
        have e2 := known_word (d := st.data) (v := 0) hzw (i := i) (by omega)
        exact e1.trans e2.symm
      · exact hkeep q (fun h ↦ H.stk_blocks h ⟨_, List.mem_cons_self, hq⟩) fun h ↦ hlt h.2
    · exact hkeep q (hB.kept.own_stk H hb hq) fun h ↦ hB.kept.own_ps H hb hq ((inRange_iff hpw).mpr (by omega))
  have hB5 := hB.move hk5 hf5 (by decide) hs5 (fun b hb ↦ List.mem_append_right _ hb) (leaf_reg hl5 (rgv (al okU 3 rfl))) (leaf_reg hl5 (rgv (al okU 6 rfl))) hrs4
  have hT5 := hT.move hf5 (by decide) (hs5.sub fun _ hb ↦ List.mem_cons_of_mem _ hb) hnw (by simp) (by simp)
  have hrdi : reg st5.data .rdi = slot m0 recFrame 752 := (leaf_reg hl5 (rgv (al okU 1 rfl))).trans (wide_ptr hA 752)
  have hrsi : reg st5.data .rsi = a.ps := (leaf_reg hl5 (rgv (al okU 2 rfl))).trans p1
  have hbl : ∀ b ∈ pb.blocks, b ∈ [(pp, np), (pw, nw)] ++ (rb, 96) :: (mid ++ pb.blocks) := fun b hb ↦ by simp [hb]
  have hnd : (pb.blocks.map (·.1)).Nodup := map_nodup hk5.own hk5.la hbl
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp (own_nodup hk5.own hk5.la)).2.1).2).2.1
  refine lib_step (hdup sp) hl5.2.2.1 (duplex_pre hE hI htb hk5 (by omega) (by decide) hSd (o := 752) (by decide) hB5.state hbl hnd hrdi hrsi) hr5 fun st6 hpc6 hsp6 hq6 _ hr6 ↦ ?_
  rw [hl5.2.2.2] at hpc6
  obtain ⟨hk6, hf6, hs6, hsv6, hch, hst6⟩ := duplex_back H hAr hk5 (by omega) hSd (o := 752) (by decide) hB5.state hbl hrdi hrsi hq6 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk5.rsp hsp6)
  have hsm := holds_sample keccakF1600 hB.holds
  have hsn : Id.run (squeeze (m := Id) keccakF1600 sp) = (challengeOf (ProverAsm.Statement.TranscriptTier.duplexed sp).state, ProverAsm.Statement.TranscriptTier.duplexed sp) :=
    ProverAsm.Transcript.X64Tier.sampled_none hsg
  rw [hsn] at hsm
  have hps' : (roundIter keccakF1600 before (j + 1)).ps = (ps2.sample keccakF1600).2 := by rw [hps]; rfl
  have hrr : roundR before j = challengeOf (ProverAsm.Statement.TranscriptTier.duplexed sp).state := by
    refine Eq.trans ?_ hsm.1
    rw [← ProverAsm.Model.Transcript.sample_fst, hps]
    rfl
  have e136 := hf6.fr (o := 136) (n := 24) (by decide) (by decide)
  refine .done _ (.inl ⟨hpc6, σ1, lines, pb, ProverAsm.Statement.TranscriptTier.duplexed sp, pp, pw, np, nw, hnw, ⟨hk6, (hB5.frame.trans (hf6.mono (L' := wroteR) (by decide))).mono (by decide), hB5.os.trans (hs6.sub fun b hb ↦ by simp [hb]), ?_, ?_,
    ⟨⟨e136.vec hB5.rs.1.1, ?_⟩, (e136.mono (by decide)).usize hB5.rs.2⟩, hf6.frWord hB5.neg (by decide) (by decide), (hsv6 .r12 rfl).trans hB5.r12, (hsv6 .r15 rfl).trans hB5.r15⟩,
    hT5.move hf6 (by decide) hs6 hnw (by simp) (by simp), ?_, ?_, ?_⟩)
  · rw [hps', ProverAsm.Model.Transcript.sample_fs]; exact hsm.2
  · rw [hps', ProverAsm.Model.Transcript.sample_proof, ProverAsm.Model.Transcript.sample_openings]; exact hst6
  · exact (Eqs.ofOwn hs6 (.inr ⟨(rb, 96), by simp, rfl, by show 24 * _ ≤ 96; omega⟩)).es hB5.rs.1.2
  · rw [hrr]; exact hch
  · rw [hsv6 .r13 rfl, leaf_reg hl5 (rgv (al okU 4 rfl))]; exact h13
  · rw [hsv6 .r14 rfl, leaf_reg hl5 (rgv (al okU 5 rfl))]; exact h14

/-- **The message and the challenge of a round.** -/
theorem round_send (hp : Placed recCode k) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hSr : addScalarStack Sr + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hj : j < 4) (hg0 : before.ps.fs.ground = none) (hlen : before.ps.proof.length + 200 < 2 ^ 61) (hpsw : FrWord m0 7824 a.ps.toNat mA) (h : RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st.data)
    (hpc : st.pc = Host.addrOf (k + 2303)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2377) ∧ DrawnAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSd : duplexStack + (recFrame + 8) ≤ S := by
    have : duplexStack ≤ addScalarStack Sr := by unfold addScalarStack; omega
    omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pp, pw, np, nw, hnw, hB, hT, hmsg, h13, hbp, h14⟩ := h
  obtain ⟨-, f2, f3, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := j) (by omega)
  have hg1 := roundIter_ground (π := keccakF1600) hg0 j
  have hl1 := roundIter_proof (π := keccakF1600) (s := before) j
  set s := roundIter keccakF1600 before j with hs
  set n := 2 ^ (before.mu - j) with hn
  have hrs4 : s.rs.length ≤ 4 := by rw [f4]; omega
  obtain ⟨u0, u1, u2, u3, u4, u5, wu0, wu1, wu2, wu3, wu4, wu5, hmcopy⟩ := es2_words m0 (hmsg hj)
  rw [← fr_off] at wu1 wu2 wu3 wu4 wu5
  set x0 := (msgSum s.p s.w).u0 with hx0
  set x2 := (msgSum s.p s.w).u2 with hx2
  have hsg : sp.ground = none := hB.holds.ground.symm.trans hg1
  have names : ∀ {f : Nat} {P : List (BitVec 64 × Nat)} {ps : ProverState} {c : Nat} {rs : List E} {σ2 : RtState} {pb : PsBufs} {sp : Sponge} {m : MachineData},
      RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb f P ps c rs σ2 lines pb sp m → (∀ b ∈ pb.blocks, b ∈ P ++ (rb, 96) :: (mid ++ pb.blocks)) ∧ (pb.blocks.map (·.1)).Nodup := fun {f P ps c rs σ2 pb sp m} h ↦ by
    have hm : ∀ b ∈ pb.blocks, b ∈ P ++ (rb, 96) :: (mid ++ pb.blocks) := fun b hb ↦ by simp [hb]
    refine ⟨hm, map_nodup h.kept.own h.kept.la hm ?_⟩
    have := (List.nodup_append.mp (own_nodup h.kept.own h.kept.la)).2.1
    exact (List.nodup_append.mp (List.nodup_cons.mp this).2).2.1
  have h7824 : WordAt st.data.dmem (fr m0 7824) 8 a.ps.toNat := hB.frame.word (by decide) (by decide) hpsw
  have hms := hmcopy st.data.dmem (fr m0 1168) (hmsg hj).1 wu0 (by rw [← fr_off]; exact wu1) (by rw [← fr_off]; exact wu2) (by rw [← fr_off]; exact wu3) (by rw [← fr_off]; exact wu4) (by rw [← fr_off]; exact wu5)
  obtain ⟨y0, y1, y2, wy0, wy1, wy2, hcy⟩ := e_words m0 hms.2.1
  obtain ⟨z0, z1, z2, wz0, wz1, wz2, hcz⟩ := e_words m0 hms.2.2
  rw [← fr_off] at wy1 wy2 wz0
  rw [← fr_off, ← fr_off] at wz1 wz2
  -- To the first `add_scalar`.
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [y0, y1, y2, z0, z1, z2, a.ps]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  obtain ⟨okL1, okL⟩ := wL_ok
  refine frame_walk H hAr hB.kept hS8 hp wL oneL hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine hB.kept.rsp.trans ((ptr_slot oneL hg 0).trans ?_).symm
      simp [slot]
    · exact hbp.trans (ptr_slot oneL hg 3184).symm
    · exact h13.trans (ptr_slot oneL hg 3136).symm
  · simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [wy0, wy1, wy2, wz0, wz1, wz2, h7824]
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hB.kept (by omega) hS8 oneL hg hl1 (rgv (al okL 0 rfl)) (by omega) okL1 (by decide)
  have hs1 := ownSame_off hx1 (off_stack H hB.kept)
  have hs1' := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hreg1 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl1 (rgv (al okL i h))
  have fr1 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord atL wL.S0 0 (o + 8) v = true) ↦ leaf_fr oneL hg hl1 h
  have hB1 := hB.move hk1 hf1 (by decide) hs1 (fun b hb ↦ List.mem_append_right _ hb) (hreg1 5 rfl) (hreg1 8 rfl) hrs4
  have hT1 := hT.move hf1 (by decide) hs1' hnw (by simp) (by simp)
  have b0 : BytesAt st1.data.dmem (fr m0 3136) x0.toBytes := hcy _ _ (fr1 (o := 3136) (al okL 9 rfl)) (by rw [← fr_off]; exact fr1 (o := 3144) (al okL 10 rfl)) (by rw [← fr_off]; exact fr1 (o := 3152) (al okL 11 rfl))
  have b2 : BytesAt st1.data.dmem (fr m0 3184) x2.toBytes := hcz _ _ (fr1 (o := 3184) (al okL 12 rfl)) (by rw [← fr_off]; exact fr1 (o := 3192) (al okL 13 rfl)) (by rw [← fr_off]; exact fr1 (o := 3200) (al okL 14 rfl))
  have hx24 : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  have ne : ∀ (l : List UInt8) (x : E), l ++ x.toBytes ≠ [] := fun l x h ↦ by
    have := congrArg List.length h
    rw [List.length_append, hx24, List.length_nil] at this
    omega
  have hrdi1 : reg st1.data .rdi = a.ps := hreg1 1 rfl
  obtain ⟨nm1, nd1⟩ := names hB1
  refine call_step (hadd σ1 sp s.ps.proof s.ps.openings _ x0 (by omega)) hl1.2.2.1
    (scalar_pre hE hI htb hk1 (by omega) (by decide) hSr (o := 3136) (by decide) hB1.state nm1 nd1 hsg hrdi1 ((hreg1 2 rfl).trans (ptr_slot oneL hg 3136)) b0) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callee_scalar hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  set ps1 := s.ps.addScalar keccakF1600 x0 with hps1
  have hh1 : Holds ps1.fs (ProverAsm.Statement.Transcript.observed sp x0) := by rw [hps1, ProverAsm.Model.Transcript.addScalar_fs]; exact holds_observe _ hB.holds _
  have hp1 : ps1.proof = s.ps.proof ++ x0.toBytes := ProverAsm.Model.Transcript.addScalar_proof ..
  have ho1 : ps1.openings = s.ps.openings := ProverAsm.Model.Transcript.addScalar_openings ..
  obtain ⟨σ2, pb2, hB2, hf2, hs2, hsv2⟩ := hB1.grow hE hI htb hSr (by rw [hp1]; exact ne _ _) ho1 hh1 hrdi1 hrs4 (by rw [hp1]; exact hq2) hsp2
  have hT2 := hT1.move hf2 (by decide) hs2 hnw (by simp) (by simp)
  have b3 := (hf2.fr (o := 3184) (n := 24) (by decide) (by decide)).bytes (by rw [hx24]) b2
  have hg2 : ps1.fs.ground = none := (scalar_ground _ _).trans hg1
  -- To the second one.
  let gT := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps]
  have hgT : gT 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  obtain ⟨okT1, okT⟩ := wT_ok
  refine frame_walk H hAr hB2.kept hS8 hp wT oneT hgT hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atT, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine hB2.kept.rsp.trans ((ptr_slot oneT hgT 0).trans ?_).symm
      simp [slot]
    · exact (hsv2 .rbx rfl).trans (hreg1 3 rfl)
    · exact ((hsv2 .rbp rfl).trans ((hreg1 4 rfl).trans (ptr_slot oneL hg 3184))).trans (ptr_slot oneT hgT 3184).symm
  obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hB2.kept (by omega) hS8 oneT hgT hl3 (rgv (al okT 0 rfl)) (by omega) okT1 (by decide)
  have hs3 := ownSame_off hx3 (off_stack H hB2.kept)
  have hreg3 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl3 (rgv (al okT i h))
  have hB3 := hB2.move hk3 hf3 (by decide) hs3 (fun b hb ↦ List.mem_append_right _ hb) (hreg3 4 rfl) (hreg3 7 rfl) hrs4
  have hT3 := hT2.move hf3 (by decide) (hs3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb) hnw (by simp) (by simp)
  have b4 := (hf3.fr (o := 3184) (n := 24) (by decide) (by decide)).bytes (by rw [hx24]) b3
  have hrdi3 : reg st3.data .rdi = a.ps := hreg3 1 rfl
  obtain ⟨nm3, nd3⟩ := names hB3
  refine call_step (hadd σ2 _ ps1.proof ps1.openings _ x2 (by rw [hp1, List.length_append, hx24]; omega)) hl3.2.2.1
    (scalar_pre hE hI htb hk3 (by omega) (by decide) hSr (o := 3184) (by decide) hB3.state nm3 nd3 (hB3.holds.ground.symm.trans hg2) hrdi3 ((hreg3 2 rfl).trans (ptr_slot oneT hgT 3184)) b4) hr3
    (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callee_scalar hr3 hl3.2.2.1 h1 h2)
  rw [hl3.2.2.2] at hpc4
  set ps2 := ps1.addScalar keccakF1600 x2 with hps2
  have hh2 : Holds ps2.fs (ProverAsm.Statement.Transcript.observed (ProverAsm.Statement.Transcript.observed sp x0) x2) := by rw [hps2, ProverAsm.Model.Transcript.addScalar_fs]; exact holds_observe _ hh1 _
  have hp2 : ps2.proof = ps1.proof ++ x2.toBytes := ProverAsm.Model.Transcript.addScalar_proof ..
  have ho2 : ps2.openings = ps1.openings := ProverAsm.Model.Transcript.addScalar_openings ..
  obtain ⟨σ4, pb4, hB4, hf4, hs4, hsv4⟩ := hB3.grow hE hI htb hSr (by rw [hp2]; exact ne _ _) ho2 hh2 hrdi3 hrs4 (by rw [hp2]; exact hq4) hsp4
  have hT4 := hT3.move hf4 (by decide) hs4 hnw (by simp) (by simp)
  have hg4 : ps2.fs.ground = none := (scalar_ground _ _).trans hg2
  refine draw_rest hp hdup hSd hE hI htb hB4 hT4 hnw hrs4 hg4 rfl hpc4 ((hsv4 .rbx rfl).trans ((hreg3 3 rfl).trans rfl)) ((hsv4 .r13 rfl).trans ((hreg3 5 rfl).trans ((hsv2 .r13 rfl).trans ((hreg1 6 rfl).trans (ptr_slot oneL hg 3136))))) ?_ hr4
  rw [(hsv4 .r14 rfl).trans ((hreg3 6 rfl).trans ((hsv2 .r14 rfl).trans (hreg1 7 rfl)))]
  exact h14

end

#guard_axioms round_send

end ProverAsm.Whir.Rec.Rounds
