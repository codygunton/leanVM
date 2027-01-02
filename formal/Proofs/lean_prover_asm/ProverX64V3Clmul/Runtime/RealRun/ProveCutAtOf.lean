module

public import ProverX64V3Clmul.Runtime.RealRun.CutAtOf
public import ProverX64V3Clmul.Runtime.RealRun.ProveAtOf
public import ProverX64V3Clmul.Runtime.RealRun.ProveCutAt
import ProverAsm.Heavy

/-!
# `ProveCutAt.lean`'s checks give `At267`

`at267_of`: with the runtime's invariant at the stop, a model choice. `runAt_of`: `RunAt` from `runParts`; `p267_of`: `P267`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement.TranscriptTier (psSize)
open ProverAsm.Statement (F192At SliceAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Sponge)

public section

section
variable [Host] {R : Rec} {s0 s : Stop} {rt : Runtime} {S : Nat} {q : BitVec 64}

theorem late_of (h : InRegions (lateRanges R s) q) : (s.disp R).Late q := by
  have h := lateMem_of h
  simpa only [ProverX64V3Clmul.Mle.FillTab.Disp.Late, LateMem, StartMem, Stop.disp] using h

theorem outW_iff (hf : fits s.dataRegions = true) (hw : 2 ≤ s.threadCount → ∀ i < s.threadCount, s.started i = true → WordAt s.data.dmem (onceAddr s.workers i) 4 0) :
    (s.disp R).W s.scratches.lines s.data.dmem q ↔ InRegions (outW R s) q := by
  unfold outW
  rw [inRegions_append, inRegions_append]
  constructor
  · rintro (⟨hT, h⟩ | h | ⟨i, hi, h⟩)
    · have hT : 2 ≤ s.threadCount := hT
      rw [ite_eq_left hT, inRegions_append]
      exact .inl (.inl (h.elim (fun h ↦ .inl (poolMem_in hf h)) fun h ↦ .inr (late_in (R := R) (s := s) h)))
    · exact .inl (.inr (inR_mem (List.mem_singleton_self _) (by rw [← disp_it R s]; exact h)))
    · exact .inr (inR_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩) h)
  · rintro ((h | h) | h)
    · split at h
      · rename_i hT
        rw [inRegions_append] at h
        exact .inl ⟨hT, h.elim (fun h ↦ .inl (poolMem_of hf hw h)) fun h ↦ .inr (late_of h)⟩
      · obtain ⟨_, h, _⟩ := h; cases h
    · obtain ⟨_, hr, h⟩ := h
      rw [List.mem_singleton.mp hr] at h
      exact .inr (.inl (by rw [disp_it R s]; exact h))
    · obtain ⟨_, hr, h⟩ := h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact .inr (.inr ⟨i, List.mem_range.mp hi, h⟩)

/-- What `threadsSameB` says. -/
structure SameT (R : Rec) (s0 s : Stop) : Prop where
  T : s.threadCount = s0.threadCount
  pool : s.pool = s0.pool
  workers : s.workers = s0.workers
  cell : s.workerIdCell = s0.workerIdCell
  tbs : s.tbs = s0.tbs
  one : ∀ i < s0.threadCount, s.started i = s0.started i ∧ (s0.started i = true → s.threadRec i = s0.threadRec i ∧ (2 ≤ s0.threadCount → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0))
  thr : (s.σP R).thr = (s0.σP R).thr

theorem sameT_of (h : threadsSameB s0 s = true) : SameT R s0 s := by
  simp only [threadsSameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hT, hP, hW, hC⟩, r5⟩, r6⟩ := h
  have one : ∀ i < s0.threadCount, s.started i = s0.started i ∧ (s0.started i = true → s.threadRec i = s0.threadRec i ∧ (2 ≤ s0.threadCount → WordAt s0.data.dmem (onceAddr s0.workers i) 4 0)) := fun i hi ↦ by
    have h := List.all_eq_true.mp r6 i (List.mem_range.mpr hi)
    rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun hs ↦ (h.2.resolve_left (by rw [h.1, hs]; decide)).imp_right fun h h2 ↦ wordAt_of (h.resolve_left (Nat.not_lt.mpr h2))⟩
  refine ⟨hT, hP, hW, hC, tbs_eq (eq_of_beq r5), one, funext fun i ↦ ?_⟩
  show (if i < s.threadCount ∧ s.started i = true then s.threadRec i else 0) = if i < s0.threadCount ∧ s0.started i = true then s0.threadRec i else 0
  rw [hT]
  by_cases hi : i < s0.threadCount ∧ s0.started i = true
  · rw [ite_eq_left hi, ite_eq_left ⟨hi.1, (one i hi.1).1.trans hi.2⟩, ((one i hi.1).2 hi.2).1]
  · rw [ite_eq_right hi, ite_eq_right fun h ↦ hi ⟨h.1, (one i h.1).1.symm.trans h.2⟩]

theorem SameT.disp (h : SameT R s0 s) : s.disp R = s0.disp R := by
  unfold Stop.disp
  rw [h.T, h.pool, h.workers, h.cell, h.tbs, h.thr]

theorem SameT.started0 (h : SameT R s0 s) (h2 : 2 ≤ s0.threadCount) (i : Nat) (hi : i < s0.threadCount) (hs : s0.started i = true) : WordAt s0.data.dmem (onceAddr s0.workers i) 4 0 := ((h.one i hi).2 hs).2 h2

theorem loose0_of {r : BitVec 64 × Nat} (hf : fits s0.dataRegions = true) (h : looseB R s0 [] r = true) (hq : InRange r.1 r.2 q) : RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q :=
  (loose_of hf h hq).resolve_right fun ⟨_, h, _⟩ ↦ by cases h

omit [Host] in
theorem sponge_of {a : BitVec 64} {sp : Sponge} (h : spongeIsB s a sp = true) : ProverAsm.Statement.TranscriptTier.FsAt s.data.dmem a sp := by
  simp only [spongeIsB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, ⟨h.1, spareOf s a, by simp [spareOf, ProverAsm.Statement.Transcript.scalarSize], rfl⟩, bytes_of h.2⟩

omit [Host] in
theorem inRegions_pair {a b : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} (h : InRange a.1 a.2 q ∨ InRange b.1 b.2 q ∨ InRegions rs q) : InRegions (a :: b :: rs) q := by
  rw [inRegions_cons, inRegions_cons]; exact h

/-- **`RunAt`** from `runParts`. `hinv`: the runtime's invariant, a model choice. -/
theorem runAt_of {v : PsView} {bl : List (BitVec 64 × Nat)} {sp : Sponge} (hf : fits s0.dataRegions = true) (hinv : rt.Inv (s.σP R) s.data.dmem) (h : (runParts R s0 s S v bl sp).all (·.2 ()) = true) :
    RunAt (proveCall R s0 rt S v) s.scratches.lines bl sp (s.σP R) s.data := by
  simp only [runParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, ⟨h2, hf'⟩, h3, h4, ⟨h5, h5'⟩, h6, ⟨h7, h7'⟩, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have t : SameT R s0 s := sameT_of h2
  have hrt := rtAt_of h1 hinv
  have hdx : reg s0.data .rdx = s0.reg .rdx := Stop.reg_data ..
  have hsp : rspOf s0.data = s0.reg .rsp := Stop.rsp_data ..
  have line0 : ∀ {q}, InRegions (lineRanges s0) q → oldLine (proveCall R s0 rt S v) q := fun ⟨_, hr, hq⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨i, List.mem_range.mp hi, hq⟩
  have hlive : ∀ b ∈ s0.liveBV.getD [], b ∈ s.liveBV.getD [] ∨ b ∈ lineRanges s0 := fun b hb ↦ (goneOf_spec _ (s.liveBV.getD []) hb).imp_right fun h ↦ by
    simp only [keptOutB, Bool.and_eq_true] at h3
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h3.1.1.2 b h)
  have own : ∀ q, (s.σP R).own q → RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := fun q ho ↦ by
    by_cases hm : (s0.data.dmem.get? q).isSome
    · by_cases ho0 : (s0.σP R).own q
      · exact .inl ho0
      rcases notOwn_cases ho0 with hc | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
      · obtain ⟨r, hr, hin⟩ := ho.1.1
        exact absurd (runtime_of hf (List.all_eq_true.mp h5 r hr) hin hm) hc
      · rcases hlive b hb with h | h
        · exact absurd ⟨b, h, hin⟩ ho.1.2
        · exact lineMem_of ⟨b, h, hin⟩
      · exact absurd ⟨b, List.contains_iff_mem.mp (List.all_eq_true.mp h5' b hb), hin⟩ ho.2
    · exact unmapped_rt hm
  have lines : ∀ i < s0.threadCount, ∀ q, InRange (lineBlock (s.scratches.lines i)).1 (lineBlock (s.scratches.lines i)).2 q → RtMem (s0.σP R) s0.threadCount s0.scratches.lines s0.data.dmem q := fun i hi q hq ↦ by
    have h := List.all_eq_true.mp h9 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [t.T]; exact hi), rfl⟩)
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h] at hq
      exact absurd hq (Nat.not_lt_zero _)
    · exact loose0_of hf h hq
  have hsh : ∀ {q}, (s0.disp R).Shared s.scratches.lines s.data.dmem q → InRegions (dSh R s) q := fun h ↦ shared_in hf' (by rw [t.disp]; exact h)
  have kept : KeptOff (fun q ↦ (s0.σP R).own q ∨ oldLine (proveCall R s0 rt S v) q) s0.data.dmem s.data.dmem := keptOut_of hf h3 (fun _ h ↦ .inr (line0 h)) fun _ h ↦ .inl h
  refine {
    frame := ⟨kept, hrt.1, hrt.2.1, sameOut_of hf h4 (fun q hq ↦ ?_) (fun _ h ↦ .inl h) fun _ h ↦ .inr (.inr (.inr h)), own, hrt.2.2, t.tbs, t.thr⟩
    keep := fun b hb hp hn ↦ (hlive b hb).resolve_right fun h ↦ ?_
    newLive := fun b hb hn p hp ↦ by
      have h := List.all_eq_true.mp h14 b hb
      rw [Bool.or_eq_true, List.contains_iff_mem] at h
      exact loose0_of hf (h.resolve_left hn) hp
    blocks := fun b hb ↦ ?_
    blOff := fun b hb p hp ↦ ⟨fun hs ↦ regionsApart_of h7 p ⟨b, hb, hp⟩ (hsh hs), fun hs ↦ regionsApart_of h7' p ⟨b, hb, hp⟩ ?_⟩
    disp := by show ProverX64V3Clmul.Mle.FillTab.DispAt (s0.disp R) _ _ _; rw [← t.disp]; exact dispAt_of hf' h8
    linesFrom := lines
    stackX := fun q hq hs ↦ regionsApart_of h10 q ?_ (hsh hs)
    ps := ?_
    since := fun hT ↦ {
      kept := fun q hl hm ↦ kept q (fun h ↦ hl (.inl (h.imp_right .inr))) hm
      own := fun q ho ↦ .inl (own q ho)
      lines := fun i hi q hq ↦ .inl (lines i hi q hq)
      threads := ⟨t.tbs, t.thr⟩
      workers := ?_
      started := fun i hi ho ↦ .inl ?_
      ids := fun hw i h0 hi ho ↦ ?_ } }
  · rw [inRegions_append] at hq
    rcases hq with ⟨r, hr, hin⟩ | hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inl (.inl (by show InRange (rspOf s0.data - _) _ q; rw [hsp]; exact hin)))
      · rw [List.mem_singleton.mp hr] at hin
        exact .inr (.inl (.inr (.inl (by show InRange (reg s0.data .rdx) _ q; rw [hdx]; exact hin))))
    · exact .inr (.inl (.inr (.inr ((outW_iff hf t.started0).mpr hq))))
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    exact hn i (List.mem_range.mp hi) he.symm
  · have h := List.all_eq_true.mp h6 b hb
    rw [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1, fun p hp ↦ loose0_of hf h.2 hp⟩
  · rw [inRegions_cons]
    exact hs.imp_left fun hs ↦ by rw [← hdx]; exact hs
  · refine inRegions_pair (hq.imp (fun hq ↦ ?_) fun hq ↦ hq.imp_left fun hq ↦ ?_)
    · rw [← hsp]; exact hq
    · rw [← hdx]; exact hq
  · show ProverAsm.Statement.TranscriptTier.ProverStateAt _ _ (reg s0.data .rdx) sp _ _ _
    rw [hdx]
    exact ⟨sponge_of h12, (psAt_of h11).2⟩
  · show ProverAsm.Runtime.wordOf s.data.dmem (s0.pool + _) 8 = ProverAsm.Runtime.wordOf s0.data.dmem (s0.pool + _) 8
    rw [wordOf_data hf', wordOf_data hf]
    have h : BitVec.ofNat 64 (wordVal s (s.pool + BitVec.ofNat 64 poolWorkers) 8) = BitVec.ofNat 64 (wordVal s0 (s0.pool + BitVec.ofNat 64 poolWorkers) 8) := t.workers
    have h := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt hf' _), Nat.mod_eq_of_lt (wordVal_lt hf _), t.pool] at h
  · have hT : 2 ≤ s0.threadCount := hT
    have hi : i < s0.threadCount := hi
    have ho : WordAt s.data.dmem (onceAddr s0.workers i) 4 0 := ho
    rw [← t.workers] at ho
    have hs := started_of hf' ho
    rw [(t.one i hi).1] at hs
    refine ⟨t.started0 hT i hi hs, ?_⟩
    show threadOf s.data.dmem s0.workers i = threadOf s0.data.dmem s0.workers i
    rw [threadOf_eq hf, ← t.workers, threadOf_eq hf', ((t.one i hi).2 hs).1]
  · have hi : i < s0.threadCount := hi
    have ho : WordAt s.data.dmem (onceAddr s.workers i) 4 0 := by rw [t.workers]; exact ho
    have hs : s0.started i = true := by rw [← (t.one i hi).1]; exact started_of hf' ho
    have hw := hw i h0 hi (t.started0 (by omega) i hi hs)
    have h := List.all_eq_true.mp h13 i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    rcases h with ((h | h) | h) | h
    · omega
    · rw [hs] at h; cases h
    · exact absurd (wordAt_iff hf hw) h
    · exact wordAt_of h

/-! ## The values -/

omit [Host] in
theorem sliceR_of {a : BitVec 64} {xs : List E} {P : BitVec 64 → Prop} (h : sliceEB s a xs = true) (hr : ∀ i < 24 * xs.length, P (a + BitVec.ofNat 64 i)) : SliceAt 24 8 (F192At P) s.data.dmem a.toNat xs := by
  simp only [sliceEB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun h0 ↦ h1 (BitVec.eq_of_toNat_eq h0), h2, noWrap_of h3, fun i hi ↦ ?_⟩
  have e : xs[i] = (f192Of s (a + BitVec.ofNat 64 (24 * i))).toE := by
    have : (eqEsOf s a xs.length)[i]? = xs[i]? := by rw [h5]
    rw [List.getElem?_eq_getElem hi, eqEsOf, List.getElem?_map, List.getElem?_range hi] at this
    exact (Option.some.inj this).symm
  rw [e, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine f192R_of (fits_of_mapped h4) (fun j hj ↦ ?_) fun j hj ↦ ?_
  · have := mappedAt_of h4 (24 * i + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := hr (24 * i + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

omit [Host] in
theorem slice_of {a : BitVec 64} {xs : List E} (h : sliceEB s a xs = true) : SliceAt 24 8 (F192At fun _ ↦ True) s.data.dmem a.toNat xs := sliceR_of h fun _ _ ↦ trivial

omit [Host] in
theorem len_of {x cap : BitVec 64} {n : Nat} (h : lenB x cap n = true) : x = BitVec.ofNat 64 n ∧ n ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 := of_decide_eq_true h

/-! The model's values of the call are those that the checks compute. -/

theorem shM_eq {v : PsView} : shM (proveCall R s0 rt S v) = shOf s0 := rfl
theorem segN_eq {v : PsView} : segN (proveCall R s0 rt S v) = (shOf s0).segLog := rfl

omit [Host] in
theorem sampledN_congr {sp sp' : Sponge} {n n' : Nat} (h : sp = sp') (h' : n = n') : ProverAsm.Statement.Commit.X64.sampledN sp n = ProverAsm.Statement.Commit.X64.sampledN sp' n' := by rw [h, h']

theorem sampled_eq {v : PsView} : ProverAsm.Statement.Commit.X64.sampledN (proveCall R s0 rt S v).sp (segN (proveCall R s0 rt S v)) = segOf s0 := sampledN_congr rfl rfl

omit [Host] in
theorem segment_def (c : Call) : segment c = Prod.fst (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)) := rfl
omit [Host] in
theorem sp1_def (c : Call) : sp1 c = Prod.snd (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)) := rfl
theorem segment_eq {v : PsView} : segment (proveCall R s0 rt S v) = (segOf s0).1 := (segment_def _).trans (congrArg Prod.fst sampled_eq)
theorem sp1_eq {v : PsView} : sp1 (proveCall R s0 rt S v) = (segOf s0).2 := (sp1_def _).trans (congrArg Prod.snd sampled_eq)

theorem ptLen_eq {v : PsView} : ptLen (proveCall R s0 rt S v) = ptLenOf s0 := by rw [ptLen, segment_eq]; rfl

theorem pointM_eq {v : PsView} : pointM (proveCall R s0 rt S v) = pointOf s0 := by rw [pointM, segment_eq]; rfl

theorem firstM_eq {v : PsView} : firstM (proveCall R s0 rt S v) = firstOf s0 := by rw [firstM, pointM_eq]; rfl

theorem eqM_eq {v : PsView} : eqM (proveCall R s0 rt S v) = eqOf s0 := rfl

theorem cwM_eq {v : PsView} : cwM (proveCall R s0 rt S v) = cwOf s0 := by rw [cwM, firstM_eq, shM_eq]; rfl

theorem tailBl_eq {v : PsView} {g : Nat → BitVec 64} : tailBl (proveCall R s0 rt S v) g = tailBlOf s0 g := by rw [tailBl, segBl, ptLen_eq, segN_eq]; rfl

theorem mu_eq {v : PsView} : fr (proveCall R s0 rt S v) 1560 = (s0.reg .rsp - BitVec.ofNat 64 2008 + BitVec.ofNat 64 1576).toNat := by
  rw [fr, show (proveCall R s0 rt S v).base = s0.reg .rsp - BitVec.ofNat 64 2008 from congrArg (· - BitVec.ofNat 64 2008) (Stop.rsp_data ..)]

/-- **`P267`** from `runParts` and `p267Parts`. -/
theorem p267_of {v : PsView} {g : Nat → BitVec 64} (hf : fits s0.dataRegions = true) (hinv : rt.Inv (s.σP R) s.data.dmem) (h : (runParts R s0 s S v (tailBlOf s0 g) (segOf s0).2).all (·.2 ()) = true)
    (h' : (p267Parts s0 s g).all (·.2 ()) = true) : P267 (proveCall R s0 rt S v) g s.data := by
  simp only [p267Parts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, ⟨b8, b8'⟩, b9, ⟨c1, c1'⟩, c2, c3, c4⟩ := h'
  have hrun := runAt_of (rt := rt) hf hinv h
  exact {
    df := df_of a1
    g30 := of_decide_eq_true a2
    g31 := of_decide_eq_true a3
    run := ⟨_, _, by rw [tailBl_eq, sp1_eq]; exact hrun⟩
    disj := by rw [tailBl_eq]; exact (disjoint_of a4).2
    seg := by rw [segment_eq]; exact slice_of a5
    segLen := by rw [segment_eq]; exact (len_of a6).1
    segCap := by rw [segment_eq]; exact (len_of a6).2
    segCap0 := by rw [segN_eq]; exact of_decide_eq_true a7
    point := by rw [pointM_eq]; exact slice_of a8
    pointLen := by rw [pointM_eq, ptLen_eq]; exact of_decide_eq_true a9
    clone := slice_of b1
    weightsLen := of_decide_eq_true b2
    mu := by rw [mu_eq, firstM_eq]; exact slice_of b3
    eq := by rw [eqM_eq]; exact slice_of b4
    eqLen := by rw [eqM_eq]; exact len_of b5
    cw := by rw [cwM_eq]; exact slice_of b6
    cwLen := by rw [cwM_eq]; exact len_of b7
    bw := sliceR_of b8 fun i hi ↦ inRd_of b8' hi
    bwLen := of_decide_eq_true b9
    inst := sliceR_of c1 fun i hi ↦ inRd_of c1' hi
    g56 := of_decide_eq_true c2
    bws := by rw [shM_eq]; exact of_decide_eq_true c3
    blPos := by rw [tailBl_eq]; exact fun b hb ↦ of_decide_eq_true (List.all_eq_true.mp c4 b hb) }

end

/-- **`At267`** at the stop `s` of the call that entered at `s0`: from `cutParts`, `runParts`, `p267Parts` and the place of the code. -/
theorem at267_of [Host] {R : Rec} {s0 s : Stop} {rt : Runtime} {S k : Nat} {v : PsView} (hinv : rt.Inv (s.σP R) s.data.dmem) (hpc : pcB s (k + 267) = true)
    (h : (cutParts R s0 s 2008 c267 (g267 s0 s) (out267 R s0 S) (lineRanges s0 ++ v.heap.proof.block 1)).all (·.2 ()) = true)
    (h1 : (runParts R s0 s S v (tailBlOf s0 (g267 s0 s)) (segOf s0).2).all (·.2 ()) = true) (h2 : (p267Parts s0 s (g267 s0 s)).all (·.2 ()) = true) :
    At267 k (proveCall R s0 rt S v) (g267 s0 s) ⟨s.data, Int64.ofNat s.pc⟩ := by
  have hf : fits s0.dataRegions = true := by
    simp only [cutParts, List.all_cons, Bool.and_eq_true] at h
    exact fits_of_mapped h.1
  have t : SameT R s0 s := by
    simp only [runParts, List.all_cons, Bool.and_eq_true] at h1
    exact sameT_of h1.2.1.1
  have e : fixG s0 2008 (g267 s0 s) = g267 s0 s := by
    funext j
    unfold g267 fixG
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  have hsp : rspOf s0.data = s0.reg .rsp := Stop.rsp_data ..
  have := at2_of (k := k) (H := NoH) (Out := Out (proveCall R s0 rt S v)) (Rel := RelC (proveCall R s0 rt S v)) (P := P267 (proveCall R s0 rt S v)) h hpc (fun q ↦ ?_) (fun q hq ↦ ?_) (by rw [e]; exact p267_of hf hinv h1 h2)
  · rw [e] at this
    exact this
  · show (s0.σP R).own q ∨ InRange (rspOf s0.data - _) _ q ∨ _ ↔ _
    rw [out267, inRegions_cons, ← outW_iff hf t.started0, hsp]
    exact Iff.rfl
  · rw [inRegions_append] at hq
    refine hq.imp_right fun hq ↦ hq.imp_left fun ⟨_, hr, hin⟩ ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨i, List.mem_range.mp hi, hin⟩

end

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.at267_of
