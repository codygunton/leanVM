import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.SegState
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.KeccakSerial
import ProverX64V3Clmul.Execute.SegWalk.Kit.FromMem
import ProverAsm.Heavy

/-!
# The call of `walk::<Segment>` for the loop's first segment

- `WalkAt`: the walk's whole precondition at a call in the claim's run, for a plan;
- **`walk_at`**: it holds at the built state (`SegState.lean`), for the loop's plan;
- **`walk_at_k`**: and for the block's second plan, whose one op is a `KECCAK`: RSI points to it, all else is the same.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegOut segInit segInterp WalkRoom)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Worker
open Cells1216 (wf)

/-- The model's start of the first segment. -/
noncomputable abbrev x5 : WalkState GPow × SegOut := segInit (St 5) pred [5, 13, 21] 0

section
variable [Host] {rt : Runtime} {j : SegJob GPow} {e : DataMem} {J : BitVec 64 → Prop} {m : MachineData} {tb : BitVec 64} {g : DataMem} {σ : RtState}

/-- **The walk's precondition at a call in the claim's run**, for the plan `plan`; `rd`: the shared reads are as at the dispatch. -/
structure WalkAt (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) (plan : Plan) (σ' : RtState) (pg : Nat → BitVec 64) (pgt : BitVec 64) (n : Nat) (bl : List Region)
    (m' : MachineData) : Prop where
  pre : SegWalkPre j.K (gRt rt j e m tb) j.S σ' plan x5 (pred.stop 13) pg pgt j.E.ga n bl m'
  bytes : WalkIn (gRun rt j e m tb) j.K (gRt rt j e m tb) j.S x5 pg pgt j.E.ga n m'
  model : WalkModel plan (pred.stop 13) x5
  room : WalkRoom plan x5
  rd : ∀ q, j.K.reads q → m'.dmem.get? q = e.get? q
  base : m'.fsBase = Host.tp

omit [Host] in
/-- The word copied with its stream. -/
private theorem word_move {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : WordAt d a n v) (he : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' b n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

omit [Host] in
/-- hashbrown's empty table has nothing to drop. -/
private theorem retain_empty : Args.emptyTbl.retain keepSeed = Args.emptyTbl := rfl

/-- **The walk's precondition at the built state.** -/
theorem walk_at (A : AtClaim rt j e J m) (tb : BitVec 64) : ∃ σ' pg pgt n bl m', WalkAt rt j e m tb thePlan σ' pg pgt n bl m' := by
  obtain ⟨g, σ, G⟩ := ghost_at A tb
  have he := G.entry A
  have hρ := G.on A
  let C := gCall rt j e m tb g σ
  let v : BitVec 64 := BitVec.ofNat 64 (wordOf g (C.fw 2096) 8)
  have hv : ∀ i < 8, g.get? (C.fw (2096 + i)) = some (Sym.byteOf v i) := fun i hi ↦ by
    have hw : WordAt g (C.fw 2096) 8 v.toNat := ⟨fun i _ ↦ G.full _, by
      show _ = (BitVec.ofNat 64 _).toNat
      rw [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Worker.wordOf_lt' g (C.fw 2096) 8)).symm⟩
    have h := ProverX64V3Clmul.BitFold.bytes_of_wordAt hw i hi
    rwa [fb_add] at h
  obtain ⟨σ', d, B⟩ := built_of A G v
  have hF := B.frame_words A G hv
  have M := B.mid A G
  have h0 : C.lo ≤ 0 := Nat.le_of_eq A.entry.rsi
  have h2 : 0 < C.hi := by
    show 0 < (NativeRustcX64.reg m .rdx).toNat
    rw [A.entry.rdx]
    decide
  have ep : C.p = pred := A.pred
  have eb : C.bs = [5, 13, 21] := A.bounds
  have es : C.s = St 5 := A.state
  have en : C.nn = 1 := by
    unfold Call.nn
    rw [ep]
    rfl
  have ens : C.ns = 1 := by
    unfold Call.ns
    rw [en, es]
    rfl
  have ec : C.pcs = 1 := A.counts
  have ek : C.blk = 8 := by
    unfold Call.blk
    rw [en]
  have cur : curAt C (C.ka 0) 0 = 5#64 := by
    unfold curAt Call.ka
    rw [ep, eb]
    rfl
  have hg : Ghosts C (gh C v) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have rdG : ∀ q, WorkerR C.K C.s C.p C.bs C.E C.hc C.hd C.ha C.hp C.hs C.lo C.hi C.pg C.n q → d.get? q = g.get? q := fun q hq ↦ M.read he h2 hq
  have mem : ∀ w ∈ [(⟨0, 192, 8, .var 61⟩ : NativeRustcX64.Write), ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 102⟩, ⟨0, 216, 8, .var 103⟩], w ∈ atW.words := by decide +kernel
  have vr : ∀ j, (ghE C v).vars j = gh C v j := fun _ ↦ rfl
  have args : C.args0 0 = fun _ ↦ none := by
    unfold Call.args0
    rw [ep]
    rfl
  have at4 : ∀ o : Nat, C.seedsA + BitVec.ofNat 64 o = C.fw (192 + o) := fun o ↦ fb_add C 192 o
  have hO : Own1 C (gh C v) 0 [(cbB, 8), (cbA, 8)] [] Args.emptyTbl (callM C d) := {
    pred := ⟨rfl, by rw [en]; decide, rfl, rfl, rfl, rfl⟩
    spill := ⟨rfl, rfl⟩
    curs := .inr ⟨by rw [en]; decide, show cbA ≠ 0 by decide, show cbB ≠ 0 by decide, by rw [ek]; rfl, fun i hi ↦ by
      rw [en] at hi
      obtain rfl := Nat.lt_one_iff.1 hi
      rw [cur]
      show WordAt d (cbA + 0#64) 8 5
      rw [BitVec.add_zero]
      exact B.cursAt A G⟩
    seeds0 := ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    rep := args ▸ Args.emptyTbl_rep
    seeds := by
      rw [retain_empty, args]
      refine ⟨⟨?_, ?_, ?_, ?_, he.aligned (Args.emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty) (by simp [Args.argsConsts]), fun i hi ↦ ?_, fun i _ hf ↦ absurd hf (by simp [Args.emptyTbl, HashTable.RawTable.Full, HashTable.ctrlEmpty])⟩,
        Args.emptyTbl_rep⟩
      · exact hF.ptr vr (mem _ (.head _)) (by decide) rfl
      · exact at4 8 ▸ hF.var vr (mem _ (.tail _ (.head _))) (by decide) rfl (by decide) (by decide)
      · exact at4 16 ▸ hF.var vr (mem _ (.tail _ (.tail _ (.head _)))) (by decide) rfl (by decide) (by decide)
      · exact at4 24 ▸ hF.var vr (mem _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide) rfl (by decide) (by decide)
      · have hi : i < 16 := hi
        exact (rdG _ (.inl ⟨_, Call.group_mem, inRange_of_lt _ hi⟩)).trans (he.emptyGroup hi)
    growth := rfl
    items := rfl
    pages := rfl
    count := rfl
    own0 := rfl
    own1 := rfl
    seg := ⟨rfl, rfl, rfl⟩
    ns := rfl }
  have z40 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (40 * 0) = a := fun a ↦ BitVec.add_zero a
  have hSD : StreamsDone C (gh C v) 0 [(stB, 40)] d := .inr ⟨by rw [ens]; decide, show stB ≠ 0 by decide, by rw [ens]; rfl, fun i hi hs ↦ by
    rw [ens] at hi
    obtain rfl := Nat.lt_one_iff.1 hi
    have S := (he.stream 0 hs).1
    have mv : ∀ o w, o + 8 ≤ 40 → WordAt g (C.hs.ptr + BitVec.ofNat 64 o) 8 w → WordAt d (stB + BitVec.ofNat 64 o) 8 w := fun o w ho hw ↦ word_move hw fun k hk ↦ by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact B.copyAt A G (by omega)
    have nx : (C.s.2.1.streams[0]).next = (curAt C (C.ka 0) 0).toNat := by
      rw [cur]
      have : ∀ (s : WalkState GPow) (_ : s = St 5) (h : 0 < s.2.1.streams.size), (s.2.1.streams[0]).next = 5 := by
        rintro _ rfl _
        rfl
      exact this _ es hs
    have gp : gh C v 134 = stB := rfl
    rw [z40] at S ⊢
    rw [gp, z40]
    refine ⟨⟨mv 16 _ (by decide) S.entries, mv 24 _ (by decide) S.len, S.present, S.size, nx ▸ mv 32 _ (by decide) S.next⟩, fun o ho w hw ↦ mv o w ?_ hw⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    omega⟩
  have hCD : CountsDone C (gh C v) [(ctB, 4)] d := .inr ⟨by rw [ec]; decide, show ctB ≠ 0 by decide, by rw [ec]; rfl, fun i hi ↦ by
    rw [ec] at hi
    exact B.countAt A G hi⟩
  have hR : RunG C (gh C v) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdf : (callM C d).df = false := by
    have h := he.df
    unfold callM
    exact h
  have hcb : (callM C d).fsBase = Host.tp := by
    unfold callM
    exact A.base
  have P := walkPre_of he h0 h2 vr (d := callM C d) hF hg (cb := [(cbB, 8), (cbA, 8)]) (sb := []) (sx := [(stB, 40)]) (xc := [(ctB, 4)]) M hO hSD hCD hR hdf rfl rfl rfl rfl rfl rfl rfl A.ok.gBlocks
    (A.ok.room 0 (Nat.lt_of_lt_of_le (by decide) A.entry.le))
  have I := walkIn_of he hρ h0 h2 A.ok.gBlocks M (d := callM C d) rfl rfl rfl rfl rfl rfl rfl (hρ.names.imp_right fun hN ↦ few_of he h2 vr hF hO hSD hCD hR hN)
  have W := walkModel_of hρ 0
  have N := A.narrow.walk 0
  have ex : C.x0 0 = x5 := by
    show segInit C.s C.p C.bs 0 = _
    rw [es, ep, eb]
  have eq : C.p.stop (C.kb 0) = pred.stop 13 := by
    unfold Call.kb
    rw [ep, eb]
    rfl
  have el : C.plan = thePlan := A.plan
  have N' : WalkRoom C.plan (C.x0 0) := N
  rw [ex, eq, el] at P W
  rw [ex] at I
  rw [ex, el] at N'
  refine ⟨σ', _, _, _, _, callM C d, P, I, W, N', fun q hq ↦ (rdG q (.inr (.inl hq))).trans ((G.same q ?_).trans (A.entry.same q (.inl (.inl (.inr (.inl hq)))))), hcb⟩
  by_cases hf : InRegions (j.F e) q
  · exact .inr (.inr hf)
  · exact .inl (.inl ⟨.inl (.inr (.inl hq)), hf⟩)

omit [Host] in
/-- A walk of a segment with the second plan has room for its events. -/
theorem room_k : WalkRoom kPlan x5 := fun t ht hh hs ↦ by
  obtain ⟨h1, h2⟩ := ProverAsm.Model.Segments.segLists ht
  have h3 : 30 * ProverAsm.Model.Execute.maxSteps + 64 ≤ 2 ^ 40 := by decide
  refine ⟨⟨ProverAsm.Model.Segments.segFits (fun pc hpc ↦ ?_) ht hh hs, ?_, fun k ↦ ?_⟩, (ProverAsm.Model.Segments.segLanes ht).trans (Nat.le_of_lt hs)⟩
  · exact Nat.zero_le _
  · change t.2.2.1.fixups.size + t.2.2.1.pending.size + 64 ≤ _
    omega
  · change (t.2.2.1.links k).length + 64 ≤ _
    have := h1 k
    omega

/-- **The same state with RSI at the second plan.** -/
theorem walk_at_k (A : AtClaim rt j e J m) {σ' : RtState} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat} {bl : List Region} {m' : MachineData} (W : WalkAt rt j e m tb thePlan σ' pg pgt n bl m') :
    WalkAt rt j e m tb kPlan σ' pg pgt n bl { m' with regs := { m'.regs with rsi := ⟨kpl⟩ } } := by
  obtain ⟨P, I, M, -, rd, hbase⟩ := W
  obtain ⟨reads, Ent, hK, hr⟩ := A.kit
  have hr' : ∀ q, plR q → j.K.reads q := fun q h ↦ hK ▸ hr q h
  have hb : Has m'.dmem (pl, 2128, wf pW) := has_plR A.block fun q hq ↦ rd q (hr' q hq)
  have S := kShared_of hb
  have hT := kPlan_of hb kProg
  have foot : ∀ q, SegWalk.sitesFoot m'.dmem (kpl + 80#64) q → plR q := S.sitesReads
  have e80 : BitVec.ofNat 64 (kpl + 80#64).toNat = kpl + 80#64 := by decide
  have hp : WordAt m'.dmem (kpl + 72#64) 8 (kpl + 80#64).toNat := S.layout.program
  have hgb : j.K.gBlocks m'.dmem j.E.ga x5.1.1.g = j.F e := by
    unfold SegJob.F
    rw [A.state]
    exact A.ok.gBlocks _ _ _ _ rd
  have sh : j.K.Shared m'.dmem kpl j.E.ga kPlan x5.1.1.g := by
    have h1 := P.shared
    rw [hK] at h1 ⊢
    refine ⟨⟨kH, SegWalk.Kit.planOk_stable theKit hr hT, by decide, ?_⟩, h1.2⟩
    refine Classical.byContradiction fun hc ↦ ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := NativeRustcX64.Sym.Cfg.common_of_not_apart (by decide) (by decide) hc
    obtain ⟨i, hi, rfl⟩ := NativeRustcX64.Sym.Cfg.addr_of_range h1 h2
    have pr : ∀ i < 8, plR (kpl + 80#64 + 16#64 + BitVec.ofNat 64 i) := by
      unfold plR InRange
      decide
    have h3 : j.E.ga.toNat ≤ (kpl + 80#64 + 16#64 + BitVec.ofNat 64 i).toNat := h3
    have h4 : (kpl + 80#64 + 16#64 + BitVec.ofNat 64 i).toNat < j.E.ga.toNat + gpowBytes := h4
    exact (A.offTable _ (pr i hi)).1 (by unfold InRange; rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 h3)]; omega)
  exact {
    pre := { P with
      shared := sh
      countsLen := P.countsLen
      planWF := kWF
      sites := ⟨_, hp, e80.symm ▸ S.sites, fun q hq ↦ by
        rw [e80] at hq
        have hq := foot q hq
        have hk := hr' q hq
        obtain ⟨-, a1, a2, -, a3⟩ := P.readsOk q hk
        refine ⟨a1, ?_, ?_, a3, a2⟩
        · rintro (h | h)
          · exact (P.wOk q h).2.2.1 hk
          · exact (P.pages.2.2.2.2.2 q h).2.2.2.1 hk
        · rintro ⟨b, hb, hin⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact (A.offTable q hq).1 hin
          · exact (A.offTable q hq).2 ⟨b, hgb ▸ hb, hin⟩⟩ }
    bytes := { I with
      prog := fun d q h ↦ by
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
        have h := hr' _ (S.hdr.2 (64 + i) (by omega))
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
        exact I.shared d _ h
      sites := fun prog hw d q h ↦ by
        obtain rfl : prog = (kpl + 80#64).toNat := hw.2.symm.trans hp.2
        rw [e80] at h
        exact I.shared d q (hr' q (foot q h))
      short := fun prog hw ↦ .inr fun a k hn h ↦ noLong_plR a k hn fun i hi ↦ by
        obtain rfl : prog = (kpl + 80#64).toNat := hw.2.symm.trans hp.2
        have h := h i hi
        rw [e80] at h
        exact foot _ h }
    model := ⟨M.cache, M.streams, M.stop⟩
    room := room_k
    rd := rd
    base := hbase }

end

#guard_axioms walk_at
#guard_axioms walk_at_k

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
