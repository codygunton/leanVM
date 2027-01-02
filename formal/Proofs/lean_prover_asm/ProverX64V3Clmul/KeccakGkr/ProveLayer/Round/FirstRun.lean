module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstJob
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldRun
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The first table's dispatch (x86-64)

- `FirstSlot`: a worker's slot after the pass, empty or with its sums and its buffer;
- `TabledCut`: the state at `5327`: each slot with its sums, and the first table's rows in the scratch's first half;
- `FirstCut.dispatch`: from `FirstCut` (`5188`) to `TabledCut`, or a refused allocation of a job.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass hiding RowsAt
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs layerJobAllocs)

set_option Elab.async false

@[expose] public section

/-- **A full slot**: the empty scratch's capacity, the capacity, the address and the length of its buffer of `g` rows, then its sums `s`. -/
structure FirstFull (g : Nat) (sl : BitVec 64) (w : Nat) (b : BitVec 64) (s : SumsW) (d : DataMem) : Prop where
  pre : WordAt d (sl + BitVec.ofNat 64 (640 * w)) 8 0
  ptr : WordAt d (sl + BitVec.ofNat 64 (640 * w + 8)) 8 8
  cap : WordAt d (sl + BitVec.ofNat 64 (640 * w + 24)) 8 (4800 * g)
  buf : WordAt d (sl + BitVec.ofNat 64 (640 * w + 32)) 8 b.toNat
  len : WordAt d (sl + BitVec.ofNat 64 (640 * w + 40)) 8 (4800 * g)
  sums : ∀ n < 72, WordAt d (sl + BitVec.ofNat 64 (640 * w + 48 + 8 * n)) 8 (s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))

/-- Slot `w` is empty, or full with the sums `v w` and the buffer `bf w`. -/
def FirstSlot (g : Nat) (sl : BitVec 64) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (w : Nat) (d : DataMem) : Prop :=
  (v w = none → WordAt d (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615) ∧ ∀ s, v w = some s → FirstFull g sl w (bf w) s d

/-- **After the first table's dispatch** (`5327`): slot `w` is empty or has its sums `v w` and its buffer `bf w`, the sums add up to the model's, and the table's rows are in the scratch's first half. The slots' number,
address and bytes are at `352`, `384` and `64`. Conditions not shown together. -/
structure TabledCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb sl : BitVec 64) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (bufL (min (firstL a).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: firstBl a P cw eb) sp pf pv σ 16 m
  keep : FirstL a m0 P x padsW cw eb m
  slots : ∀ w < a.X.T, FirstSlot (min (firstL a).m 4) sl v bf w m.dmem
  total : combine xorS zeroSums a.X.T (fun w ↦ (v w).getD zeroSums) = firstSums a d x padsW
  rows : RowsAt m.dmem (half a false).1 (firstRows a d x) (firstL a).len
  vec : FW m0 m 352 a.X.T ∧ FW m0 m 384 sl.toNat ∧ FW m0 m 64 (640 * a.X.T)
  regs : reg m .r12 = BitVec.ofNat 64 a.X.T ∧ reg m .r14 = P.packW
  padsOf : ∃ padsIn, (∀ i, ProverAsm.Model.KeccakGkr.Power.Words (3 * keccakBits) (padsIn.getD i zeroRow)) ∧ padsW = firstPads a d x padsIn
  drive : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)

end

public section

section
variable {M : PassModel} {dst sl : BitVec 64} {cs : List Claim} {d : DataMem}

/-- A slot after its worker's claims. -/
theorem firstSlot_of {w : Nat} (hm : ∀ u n, u + n ≤ 640 → Mapped d (sl + BitVec.ofNat 64 (640 * w + u)) n) (haft : (passSlot (tableLay sl dst) M).After w (cs.filter (·.worker == w)) d) :
    FirstSlot M.group sl (sumsOf (tableLay sl dst) M cs) (fun w ↦ slotBuf d (tableLay sl dst) w) w d := by
  unfold Layer.WSlot.After at haft
  unfold FirstSlot sumsOf
  by_cases hcs : cs.filter (·.worker == w) = []
  · rw [ite_eq_left hcs] at haft
    rw [ite_eq_left hcs]
    exact ⟨fun _ ↦ ⟨hm 0 8 (by decide), haft⟩, fun _ h ↦ by cases h⟩
  · rw [ite_eq_right hcs] at haft
    rw [ite_eq_right hcs]
    refine ⟨fun h ↦ (by cases h), fun s' h ↦ ?_⟩
    obtain rfl := Option.some.inj h
    have h2 : SlotHolds (tableLay sl dst) M w _ d := haft.2
    obtain ⟨q0, q1, q2, q3⟩ := h2
    have at_ : ∀ {o v : Nat}, WordAt d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 o) 8 v → WordAt d (sl + BitVec.ofNat 64 (640 * w + o)) 8 v := fun h ↦ by rwa [Prove.add_add_ofNat] at h
    refine ⟨at_ (o := 0) (q0 0 (show 0 < 3 by decide)), at_ (o := 8) (q0 1 (show 1 < 3 by decide)), at_ (o := 24) q1, ⟨hm 32 8 (by decide), ?_⟩, at_ (o := 40) q2, fun n hn ↦ ?_⟩
    · show _ = (BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 32) 8)).toNat
      rw [Prove.add_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (⟨hm 32 8 (by decide), rfl⟩ : WordAt d _ 8 _))]
    · have : WordAt d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 * n)) 8 _ := q3 n hn
      rwa [Prove.add_add_ofNat, Prove.add_add_ofNat, ← Nat.add_assoc] at this

end

section
variable [Host] {rt : Runtime} {k S S' Sj k3 : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {cw eb sl : BitVec 64} {st : MachineState}

omit [Host] in
theorem table_call : (699, some "calloc@GOTPCREL") ∈ callsIn ProverSumsClosure1.code 0 ProverSumsClosure1.code.length := by heavy_decide

/-- **A stop of the first table's job is an end of `prove_layer`.** -/
theorem table_stop {k1 k2 kF : Nat} (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2) (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3)
    (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF) {s0 s : MachineState} (h : ClaimNull (tableCalls k3) s) : Refused k s0 s := by
  obtain ⟨x, hx, r, r1, r2, r3, r4⟩ := h
  obtain rfl := List.mem_singleton.mp hx
  have hm := mem_libs (k := k3) table_call (f := "calloc") (fails := (· = 0)) rfl
  obtain ⟨calls, hc, hm⟩ := jobs_mem (ks := [k1, k2, k3, kF]) (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hm
  exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, ⟨.inl r4.1, r4.2⟩⟩

/-- **The first table's dispatch.** -/
theorem FirstCut.dispatch {k1 k2 kF kA : Nat} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2)
    (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3) (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF) (hpA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (he : LEntry (a.call rt S m0))
    (F : PassFile (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) {V : WitLayer.WitV} (W : WitM (a.call rt S m0) (packLog a.steps) V) (L : SiteLib (a.call rt S m0) Sj) (hroom : tableFrame + addFrame + S' ≤ Sj)
    (hbud : rt.budget ≤ S') (hal : a.table.1.toNat % 8 = 0) (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 5188)) {s0 : MachineState} :
    Eventually (step1 Host.exe) (fun s ↦ Refused k s0 s ∨ s.pc = Host.addrOf (k + 5327) ∧ ∃ lines' σ' v bf, TabledCut rt S a d m0 lines' P x padsW sp pf pv σ' cw eb sl v bf s.data) st := by
  have hK := tabFit F
  have j := H.siteJob h3 hpA he F N W hal hroom hbud
  have hk := H.head he F hpc j.lt
  have hI := (H.tableIn he F N W hal hroom hbud (e := st.data.dmem) fun _ _ ↦ rfl).mem
  refine (job_run tabKit hp he hK L H.pt.run hk j).mono fun s hs ↦ hs.imp (table_stop h1 h2 h3 h4) fun ⟨σ', lines', cs, E⟩ ↦ ?_
  have hr := H.pt.run
  have hz := H.keep.sizes.1
  have hpz := H.keep.sizes.2
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  obtain ⟨t1, t2, t3⟩ := tasks_le z2 z3
  have sl0 : (sl, 640 * a.X.T) ∈ (sl, 640 * a.X.T) :: firstBl a P cw eb := List.mem_cons_self ..
  set M := firstPM a d x padsW V with hM
  set g := min (firstL a).m 4 with hg
  have hMg : M.group = g := rfl
  have hBf : ∀ q, firstBf a sl q → Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q := fun q hq ↦ firstBf_ours N hz hq
  have hH : ∀ w, (passSlot (tableLay sl (half a false).1) M).slots.H w s.data.dmem =
      if wordOf s.data.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 = 18446744073709551615 then [] else [(slotBuf s.data.dmem (tableLay sl (half a false).1) w, 38400 * g)] := fun w ↦ rfl
  obtain ⟨R, K⟩ := E.run he hK F.free hr H.pt.rsp H.pt.df (E.regs (.rbp, .kept .rbp) (by simp [ProveLayer.tabK])) hBf fun w _ ↦ by
    rw [hH]
    split
    · exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
    · exact ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; show 0 < 38400 * g; omega, List.pairwise_singleton _ _⟩
  -- What the dispatch kept.
  have kp : ∀ {q}, Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: firstBl a P cw eb) q → ¬firstBf a sl q → s.data.dmem.get? q = st.data.dmem.get? q := fun {q} ho hb ↦ by
    have hoff := ours_off he hr ho
    have hkeep : Keep (a.call rt S m0) σ st.data.dmem q := ho.elim (fun ho ↦ rs_keep he hr (out_rs ho)) fun ⟨b, hb, hq⟩ ↦ hr.blk_keep he hb hq
    exact (K.keep q ⟨hkeep, fun hl ↦ hoff.1 (Disp.shared_iff.mpr (.inr hl)), fun hw ↦ hw.elim (fun hw ↦ hoff.1 (.inl hw)) hb⟩).1
  have hdst : ∀ {q}, InRange (half a false).1 (38400 * ((firstL a).live * 2)) q → InRange a.table.1 (8 * a.table.2) q := fun h ↦ Nat.lt_of_lt_of_le h (by omega)
  have kb : ∀ {b : Region}, b ∈ firstBl a P cw eb → Same (InRange b.1 b.2) st.data.dmem s.data.dmem := fun {b} hb q hq ↦ kp (.inr ⟨b, List.mem_cons_of_mem _ hb, hq⟩) fun hf ↦ hf.elim (fun hf ↦ hr.head_off he hb hq hf)
    fun hf ↦ (hr.block_off he (List.mem_cons_of_mem _ hb) hq).2.2 ⟨_, scratch_rs (List.mem_cons_self ..), hdst hf⟩
  have kd : Same (InRange a.pads.1 76800) st.data.dmem s.data.dmem := fun q hq ↦ by
    have hq1 : InRange a.pads.1 (8 * a.pads.2) q := by rw [hpz]; exact hq
    have nrs : ∀ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], NoWrap b.1 b.2 := fun b hb ↦ (he.rsOk b (scratch_rs hb)).1
    refine kp (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq1⟩)) fun hf ↦ hf.elim (fun hf ↦ (hr.block_off he sl0 hf).2.2 ⟨_, scratch_rs (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq1⟩) fun hf ↦ ?_
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp he.rsApart).2).2).2 |>.1 _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_self ..))
      (nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hq1 (hdst hf)
  have kf : Same (FrB m0 firstR) st.data.dmem s.data.dmem := (K.eff (K := []) fun _ h ↦ absurd h List.not_mem_nil : Eff (a.call rt S m0) [] _ _ _).fr (by decide)
  -- The slots.
  have hslm : ∀ {u n : Nat}, u + n ≤ 640 * a.X.T → Mapped s.data.dmem (sl + BitVec.ofNat 64 u) n := fun {u n} hu t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact E.site.kept _ (fun hm ↦ hr.live_off (hr.blocks _ sl0).1 (inRange_of_lt sl (show u + t < 640 * a.X.T by omega)) |> fun h ↦ by
      rcases hm with hm | hm | ⟨w, hw, hm⟩
      · exact h (.inl hm)
      · exact h (.inr hm)
      · exact (hr.blOff _ sl0 _ (inRange_of_lt _ (show u + t < 640 * a.X.T by omega))).1 (Disp.shared_iff.mpr (.inr ⟨w, hw, hm⟩)))
      (Option.isSome_iff_ne_none.mpr fun e ↦ hr.live_off (hr.blocks _ sl0).1 (inRange_of_lt sl (show u + t < 640 * a.X.T by omega)) (.inr (by rw [e]; rfl)))
  have haft := E.slots.after
  have n0 : ∀ t, M.seg t = t / firstTasks a ∧ M.r0 t = g * (t % firstTasks a) ∧ M.n t = min ((firstL a).live - g * (t % firstTasks a)) g ∧ M.at_ t 0 = (firstL a).live * (t / firstTasks a) + g * (t % firstTasks a) := fun t ↦ ⟨rfl, rfl, rfl, rfl⟩
  have n1 : M.nTasks = 2 * firstTasks a := rfl
  have n2 : ∀ t < M.nTasks, t / firstTasks a < 2 := fun t ht ↦ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← n1]; exact ht)
  -- A task's rows are the model's.
  have hrow : ∀ t < M.nTasks, ∀ j < M.n t, M.wr (M.seg t) (M.r0 t) j = firstWrite a d x (M.seg t) (M.r0 t + j) := fun t ht j hj ↦ by
    rw [(n0 t).2.2.1] at hj
    have hs := n2 t ht
    have h2r : 2 ∣ M.r0 t := by rw [(n0 t).2.1]; exact Dvd.dvd.mul_right z4 _
    have hlt : M.r0 t + j < 2 * a.witness.written := by rw [(n0 t).2.1]; have e : (firstL a).live = 2 * a.witness.written := rfl; omega
    refine tableWr_eq h2r fun i ↦ (W.has _ ?_ _ ?_).2 i
    · show (roundsOf a d).getD (M.seg t) 0 ≤ 24
      rw [show roundsOf a d = [12 - d, 24 - d] from view_rounds N, (n0 t).1]
      generalize t / firstTasks a = s at hs
      interval_cases s
      · show 12 - d ≤ 24; omega
      · show 24 - d ≤ 24; omega
    · have : a.witness.written ≤ 2 ^ (packLog a.steps - 5) := N.written
      omega
  have hbl := slotsB_bufL haft
  have hwords : ∀ {o v : Nat} {y : BitVec 64}, WordAt s.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 y.toNat → y = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 s.data o v := fun {o v y} h1 h2 h3 ↦ by
    subst h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3, ← lf_eq (a.call rt S m0) o] at h1
    exact h1
  have hT64 : 640 * a.X.T ≤ 2 ^ 64 ∧ a.X.T < 2 ^ 64 := by have := (hr.block_reg he sl0).2.2.1; unfold NoWrap at this; simp only at this; omega
  have hrows : ∀ t < M.nTasks, Layer.Pass.RowsAt (tableLay sl (half a false).1) M t s.data.dmem := fun t ht ↦ by
    obtain ⟨cs', h4, h5⟩ := E.post
    obtain ⟨c, hc, h8, h9⟩ := OpenFolds.tiles_cover h4 (Nat.zero_le t) ht
    exact h5 c hc t h8 h9
  obtain ⟨r9, rdi, r8, r12, -, -⟩ := H.regs
  have hlt8 : 640 * a.X.T < 2 ^ 64 := by
    rcases Nat.lt_or_ge (640 * a.X.T) (2 ^ 64) with h | h
    · exact h
    · have : 640 * a.X.T = 2 ^ 64 := Nat.le_antisymm hT64.1 h
      omega
  have hp14 : reg s.data .r14 = P.packW := by
    have h := E.regs (.r14, .word 24) (by simp [ProveLayer.tabK])
    have h : reg s.data .r14 = BitVec.ofNat 64 (wordOf st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 24) 8) := h
    rw [← lf_eq (a.call rt S m0) 8] at h
    refine h.trans ?_
    rw [show wordOf st.data.dmem (lf (a.call rt S m0).m0 8) 8 = P.packW.toNat from H.keep.words3.packW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨E.pc, lines', σ', sumsOf (tableLay sl (half a false).1) M cs, fun w ↦ slotBuf s.data.dmem (tableLay sl (half a false).1) w, ⟨E.site.rsp, (E.regs (.rbp, .kept .rbp) (by simp [ProveLayer.tabK])).trans H.pt.rbp, E.site.df, saved_keep' he hr H.pt.saved K fun q hq ↦ .inl fun hs ↦ ?_, by rw [hbl] at R; exact R⟩,
    H.keep.congr kf (fun q ⟨b, hb, hq⟩ ↦ kb hb q hq) kd, fun w hw ↦ firstSlot_of (fun u n hu ↦ hslm (by have : w < a.X.T := hw; omega)) (haft w hw), ?_, fun z hz' ↦ ⟨?_, fun w hw ↦ ?_⟩,
    ⟨hwords (E.words (368, 8, .kept .r9) (by simp [ProveLayer.tabK]) rfl) r9 hT64.2, ?_, hwords (E.words (80, 8, .kept .r8) (by simp [ProveLayer.tabK]) rfl) r8 hlt8⟩, ⟨(E.regs (.r12, .kept .r12) (by simp [ProveLayer.tabK])).trans r12, hp14⟩, H.padsOf, H.drive⟩
  · rcases hq with hq | hq | hq
    · exact hr.stackX q (.inl hs) (Disp.shared_iff.mpr (.inr hq))
    · exact hr.stackX q (.inl hs) (.inl hq)
    · exact (ours_off he hr (hBf q hq)).2.2.1 hs
  · refine Eq.trans (sumsOf_total (tableLay sl (half a false).1) M (cs := cs) E.slots.tiles) ?_
    have hMp : M = passM (basisAt x.s) x.s (roundData a x.s) a.X.T (firstL a) padsW (a.claim.point.drop 5) M.wr := by simp only [hM, firstPM, firstSW, firstSP, TableModel.pass, passM]
    rw [hMp]
    refine tasks_sums (tb := basisAt x.s) fun t ht j hj w hw ↦ ?_
    rw [← hMp] at hj ⊢
    exact congrFun (hrow t ht j hj) w
  · have hz' : 38400 * (z + 1) ≤ 38400 * (2 * (firstL a).live) := Nat.mul_le_mul_left _ hz'
    have this : (half a false).1.toNat + 38400 * ((firstL a).live * 2) ≤ 2 ^ 64 := hI.dstNw
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · have hrt := row_task (L := firstL a) (g := g) t2 hz'
    rw [show ((firstL a).live + g - 1) / g = firstTasks a from rfl] at hrt
    obtain ⟨t, j, ht, hj, e1, e2, e3⟩ := hrt
    have hj' : j < M.n t := by rw [(n0 t).2.2.1]; exact hj
    have h7 : WordAt s.data.dmem ((half a false).1 + BitVec.ofNat 64 (38400 * (M.at_ t 0 + j) + 8 * w)) 8 (M.wr (M.seg t) (M.r0 t) j w) := hrows t (n1 ▸ ht) j hj' w hw
    rw [(n0 t).2.2.2, e1, hrow t (n1 ▸ ht) j hj', (n0 t).1, (n0 t).2.1, e2, e3] at h7
    rw [Prove.add_add_ofNat]
    unfold firstRows
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hz', Option.getD_some]
    exact h7
  · have h3 := E.words (400, 8, .kept .rdi) (by simp [ProveLayer.tabK]) rfl
    have h3 : WordAt s.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (384 + 16)) 8 (reg st.data .rdi).toNat := h3
    rw [rdi, ← lf_eq (a.call rt S m0) 384] at h3
    exact h3

end

end

#guard_axioms table_stop
#guard_axioms FirstCut.dispatch

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
