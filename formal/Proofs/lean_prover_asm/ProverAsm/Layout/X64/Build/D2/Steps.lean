module

public import ProverAsm.Layout.X64.Build.D2.Inline
public import ProverAsm.Runtime.X64.CallRule

/-!
# The pad tail's dispatch (D2): the inline path (x86-64)

- `edge_step`: an edge of D2, whose walk writes the frame and `IN_TASK`.
- `memset_step`: a chunk's `memset`. `inline_run`: the loop, to D2's end with the rest zeroed.
- `start_step`: S2's end, to the publication, to the loop or to D2's end.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Runtime (wordAt_zero_iff)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell : BitVec 64}
    {sc
    : Scratches}
    {a : BuildArgs} {k : Nat}
  {tb : BitVec 64} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
      {st st1 : MachineState} {J : Nat}

/-- D2's facts, for the thread's block `tb`. -/
abbrev TailT (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Tail cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0 J g d

/-- **D2's facts across writes** in the frame, in `IN_TASK`, on the callees' stack, and in the rest's words from `J` on.
-/
theorem Tail.write (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {d d1 : MachineData}
    (H : TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g d) (hJ : J ≤ (g 183).toNat) (hdf : d1.df = d.df)
    (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ scratchRet m0 S q) ∨
      ∃ i, J ≤ i ∧ i < (g 183).toNat ∧ InRange (g 182 + BitVec.ofNat 64 (8 * i)) 8 q) {J' : Nat}
    (hz : ∀ i < J', J ≤ i → WordAt d1.dmem (g 182 + BitVec.ofNat 64
        (8 * i)) 8 0) : TailT cold rt S σ0 T pool wp cell sc a k
    tb m0 J' g d1 := by
  have lo : ∀ {q}, σ0.own q ∨ Unm m0 q → ¬ (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      scratchRet m0 S q) := fun hq hx ↦
    have hl := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)
    hx.elim hl.1 fun hx ↦ hx.elim hl.2.1 hl.2.2
  have wb : ∀ {i q}, i < (g 183).toNat → InRange (g 182 + BitVec.ofNat 64 (8 * i)) 8 q →
      InRange (g 95) (8 * (g 94).toNat) q ∧ (σ0.own q ∨ Unm m0 q) := fun {i q} hi hq ↦ by
    obtain ⟨placed, h1, h2, σ, P, hl, ho⟩ := H.word (by omega)
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have : InRange (g 95) (8 * (g 94).toNat) (g 182 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
      rw [h1, add_ofNat_add, add_ofNat_add]
      exact inR _ (by omega)
    exact ⟨this, ho _ this⟩
  refine H.step (fun _ _ ↦ rfl) hdf (fun σ P hlq ↦ ⟨σ, P.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hs fun q
      hq ↦ ?_, fun _ hb _ _ ↦ hb⟩)
    (fun x hx q hq ↦ hs q fun hw ↦ ?_) fun i hi ↦ ?_
  · rcases hW q hq with (hx | hx | hx) | ⟨i, h1, h2, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · obtain ⟨b1, b2⟩ := wb h2 hx
      obtain ⟨placed, e1, e2, -⟩ := H.word (by omega)
      exact .inr (.inr (.inr (.inr ⟨_, hlq (by omega), b1, looseF_own b2⟩)))
  · obtain ⟨b1, b2⟩ := H.blocks hx hq
    rcases hW q hw with hy | ⟨i, h1, h2, hy⟩
    · exact lo b1 hy
    · exact b2 (wb h2 hy).1
  · by_cases hij : J ≤ i
    · exact hz i hi hij
    · refine (H.zero i (by omega)).of_agree fun j hj ↦ hs _ fun hw ↦ ?_
      have hin := inR (g 182 + BitVec.ofNat 64 (8 * i)) hj
      rcases hW _ hw with hy | ⟨i', h1, h2, hy⟩
      · exact lo (wb (by omega) hin).2 hy
      · obtain ⟨placed, e1, e2, σ, P, hl, ho⟩ := H.word (by omega)
        have hnw : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := (P.rt.1.2.1.2.2 _ hl).2.1
        have e : ∀ {c}, 8 * placed + c < 8 * (g 94).toNat → (g 182 + BitVec.ofNat 64 c).toNat = (g 95).toNat +
            (8 * placed + c) := fun hc ↦ by
          rw [e1, add_ofNat_add]
          exact toNat_add_ofNat _ _ (by omega)
        rw [Sym.inRange_iff (by rw [e (by omega)]; omega), e (by omega), add_ofNat_add, e (by omega)] at hy
        omega

/-- **An edge of D2.** -/
theorem edge_step (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT k m0 A P g st)
    (hAr : A.rs = rsE) (H : TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g st.data) (hJ : J ≤
        (g 183).toNat) {lf : Leaf}
    {t : Tgt}
    (ho : oldTo 260 A tgtD lf = true) (hs : lf.stop = .at t.e.B.i) (ht : tgtD t.e.B.i = some t) (hn : t.na = [] ∧
    t.nb = [] ∧ t.e.res = [] ∧ t.e.resM = [])
    (hok : edgeT A limF t lf.S = true) (hl : lf.Holds (A.envAt k g st.data) k st1) :
    AtT k m0 t.e.B (fun g' d ↦ TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g' d ∧ (∀ j < 260, g' j = g j) ∧
      g' = gOf (σB t.e lf.S) (A.envAt k g st.data)) (gOf (σB t.e lf.S) (A.envAt k g st.data)) st1 := by
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hs] at hpc
  obtain ⟨h1, h2⟩ := oldTo_spec ho (.inl hs) ht
  rw [hn.2.2.1, hn.2.2.2] at h1
  have he : ∀ j < 260, gOf (σB t.e lf.S) (A.envAt k g st.data) j = g j := fun j hj ↦ gOf_low h2 _ hj
  refine hA.edge hm hpc hok (fresh2_none h1) (fun q hq ↦ by rw [hn.1] at hq; exact absurd hq List.not_mem_nil)
    (fun q hq ↦ by rw [hn.2.1] at hq; exact absurd hq List.not_mem_nil) fun hk hso hdf ↦ ⟨?_, he, rfl⟩
  exact (H.write h hS8 hJ hdf hk hso (fun q hq ↦
      .inl ((inLimF h hA (by rw [hAr]; rfl) (by rw [hAr]; rfl) H.base.base.2.2.2.1 hq).imp_right .inl))
    fun i hi hij ↦ absurd hi (by omega)).congr he

/-- The rest's length: `q`'s block does not wrap around. -/
theorem rest_le (H : TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g st.data) : (g 183).toNat ≤ 2 ^ 61 := by
  rcases Nat.eq_zero_or_pos (g 183).toNat with h0 | h0
  · omega
  · obtain ⟨placed, h1, h2, σ, P, hl, -⟩ := H.word h0
    have : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := (P.rt.1.2.1.2.2 _ hl).2.1
    omega

omit [Host] in
theorem self_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The loop's facts** at task `t`: the ghost, a task left, the chunks before it zeroed. -/
abbrev LoopAt (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (t J : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g d ∧ g 260 = BitVec.ofNat 64 t ∧ t < nT (g 183).toNat ∧ J ≤
      (g 183).toNat

/-- A word of the rest is loose and in `q`'s block. -/
theorem word_loose (H : TailT cold rt S σ0 T pool wp cell sc a k tb m0 J g st.data) {i : Nat} (hi : i < (g 183).toNat)
    {q : BitVec 64}
    (hq : InRange (g 182 + BitVec.ofNat 64 (8 * i)) 8 q) : InRange (g 95) (8 * (g 94).toNat) q ∧
    (σ0.own q ∨ Unm m0 q) := by
  obtain ⟨placed, h1, h2, σ, P, hl, ho⟩ := H.word (by omega)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have : InRange (g 95) (8 * (g 94).toNat) (g 182 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    rw [h1, add_ofNat_add, add_ofNat_add]
    exact inR _ (by omega)
  exact ⟨this, ho _ this⟩

/-- **A chunk's `memset`**, from the leaf that calls it. -/
theorem memset_step (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hms : MemsetSpec rt Sr) {t : Nat}
    (hA : AtT k m0 cMS (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t (65536 * t)) g st) {lf : Leaf}
    (ho : oldTo 260 cMS tgtD lf = true)
    (hstop : lf.stop = .call "memset" 1226) (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : lf.S.reg .rdi = some atU)
    (hrdx : lf.S.reg .rdx = some bytesU)
    (hrsi : lf.S.reg .rsi = some (.lit 0)) (hσ : σB { B := cMR, call := some "memset" } lf.S = [])
    (hok : callT cMS limF { e := { B := cMR, call := some "memset" } } lf.S = true)
    (hl : lf.Holds (cMS.envAt k g st.data) k st1) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT k m0 cMR (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t
        (min (65536 * (t + 1)) (g 183).toNat)) g' st2 ∧
      g' 183 = g 183) st1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨H, h260, htn, hJ⟩ := hA.p
  have hn := rest_le H
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  have hlt : 65536 * t < (g 183).toNat := by unfold nT at htn; omega
  obtain ⟨L, hL⟩ : ∃ L, L = min 65536 ((g 183).toNat - 65536 * t) := ⟨_, rfl⟩
  have eDi : reg st1.data .rdi = g 182 + BitVec.ofNat 64 (8 * (65536 * t)) := (hm.regs _ _ hrdi).trans (at_eval h260)
  have eDx : (reg st1.data .rdx).toNat = 8 * L := by
    have e : reg st1.data .rdx = BitVec.ofNat 64 (8 * min 65536 ((g 183).toNat - 65536 * t)) :=
      (hm.regs _ _ hrdx).trans (bytes_eval (n := (g 183).toNat) (self_ofNat _) h260 hn hlt)
    rw [e, ← hL, BitVec.toNat_ofNat]
    omega
  have eSi : reg st1.data .rsi = BitVec.ofNat 64 0 := hm.regs _ _ hrsi
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA rfl hm hrsp
  have hk01 := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf (callT_writes hok)
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := H.base.base.2.2.2.1
  have H1 : TailT cold rt S σ0 T pool wp cell sc a k tb m0 (65536 * t) g st1.data :=
    H.write h hS8 hJ hm.df hk01 hso (fun q hq ↦ .inl ((inLimF h hA rfl rfl h56 hq).imp_right .inl)) fun i hi hij ↦
        absurd hi (by omega)
  -- The chunk's bytes.
  have chunk : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → ∃ i, 65536 * t ≤ i ∧ i < 65536 * t + L ∧
      InRange (g 182 + BitVec.ofNat 64 (8 * i)) 8 q := fun q hq ↦ by
    rw [eDi, eDx] at hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    refine ⟨65536 * t + j / 8, by omega, by omega, ?_⟩
    rw [add_ofNat_add, show 8 * (65536 * t) + j = 8 * (65536 * t + j / 8) + j % 8 by omega, ← add_ofNat_add]
    exact inR _ (by omega)
  have cl : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → InRange (g 95) (8 * (g 94).toNat) q ∧
      (σ0.own q ∨ Unm m0 q) := fun q hq ↦ by
    obtain ⟨i, h1, h2, h3⟩ := chunk q hq
    exact word_loose H1 (by omega) h3
  have lo : ∀ {q}, σ0.own q ∨ Unm m0 q → ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
      ¬ scratchRet m0 S q := fun hq ↦
    loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)
  obtain ⟨placed, p1, p2, σ, P1, hlq, -⟩ := H1.word (by omega)
  have hpre0 := P1.pre h (Sr := 0) (by omega) hrsp1
  have hpreS := P1.pre h hSr hrsp1
  have hqm := P1.rt.1.2.1.2.2 _ hlq
  have hnwq : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := hqm.2.1
  have eB : (reg st1.data .rdi).toNat = (g 95).toNat + (8 * placed + 8 * (65536 * t)) := by
    rw [eDi, p1, add_ofNat_add]
    exact toNat_add_ofNat _ _ (by omega)
  have hsc : ∀ q, scratch st1.data Sr q → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q ∧ scratchRet m0 S q :=
      fun q hq ↦
    ⟨(Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hq).1, Fragment.callee_scratchRet h.rtPre.1 hSr hrsp1
      (ProverX64V3Clmul.Trace.scratchRet_of_scratch hq)⟩
  have hmp : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ DataRule rt (CopyMem Sr st1.data) st1.data := by
    refine ⟨⟨hpre0.1, fun i hi ↦ BarFix.mapped hqm.1 (cl _ (inR _ hi)).1, by unfold NoWrap; rw [eB, eDx]; omega, ?_⟩,
        hpreS.1, .of_rt (.of (by rw [hrsp1, Fragment.fragBase_toNat h.2.2.1.1]; have : (rspOf m0).toNat % 16 = 0 := h.2.1; have := h.2.2.1.1; omega) (hm.df.trans H.base.base.1)) hpreS fun q hq ho ↦ ?_⟩
    swap
    · obtain ⟨j, hj, rfl⟩ := inRange_eq (cl q hq).1
      exact P1.rt.1.2.1.1 _ hlq j hj ho
    refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by rw [eDx]; omega) (by decide) fun i hi hin ↦
        (lo (cl _ hin).2).1 ?_
    rw [hrsp1]
    exact Nat.lt_of_lt_of_le (inR _ hi) (by decide)
  obtain ⟨o1, -⟩ := oldTo_spec ho (.inr (.inl ⟨_, hstop⟩)) (t := { e := { B := cMR, call := some "memset" } }) rfl
  refine (hA.call (P' := fun g' d ↦ LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t (min (65536 * (t + 1))
      (g 183).toNat)
      g' d ∧ g' 183 = g 183)
    hm hok hpc rfl hms hmp fun st2 hq ↦ ?_).mono fun st2 ⟨g', _, hA'⟩ ↦ ⟨g', hA'.imp hA'.p.1, hA'.p.2⟩
  obtain ⟨⟨⟨dm, ⟨-, hz, hs1, hsv⟩, hs2⟩, hk12⟩, hdf2⟩ := hq
  have hg : ∀ j, gC (σB { B := cMR, call := some "memset" } lf.S) [] [] (cMS.envAt k g st.data) st2.data j = g j :=
      fun j ↦
    gok_keep (gC_gok _ _ _ _ _) (by rw [hσ]; rfl) rfl
  have hW : SameOutside st1.data.dmem st2.data.dmem fun q ↦ scratch st1.data Sr q ∨ InRange (reg st1.data .rdi)
      (reg st1.data .rdx).toNat q :=
    fun q hq ↦ (hs2 q fun hx ↦ hq (.inl hx)).trans (hs1 q fun hx ↦ hq (.inr hx))
  refine ⟨_, hW, fun q _ hmq ↦ hk12 q hmq, hsv.1, fun i b n hr j hj hw ↦ ?_, fresh2_none o1, fun _ hq ↦
      absurd hq List.not_mem_nil,
    fun _ hq ↦ absurd hq List.not_mem_nil, ⟨?_, (hg 260).trans h260, by rw [hg 183]; exact htn, by
        rw [hg 183]; exact Nat.min_le_right _ _⟩, hg 183⟩
  · rcases reg_cls hA rfl rfl H.base hr hj with hx | ⟨x, hx, hin⟩
    · rcases hw with hw | hw
      · exact ((keep_off h hS8 hx).2.2 (hsc _ hw).1).elim
      · exact (keep_loose h hS8 hx (loose_mono (rs := []) (fun _ hb ↦ absurd hb List.not_mem_nil)
          (looseF_own (cl _ hw).2))).elim
    · obtain ⟨b1, b2⟩ := H.blocks hx hin
      rcases hw with hw | hw
      · exact ((lo b1).2.2 (hsc _ hw).2).elim
      · exact (b2 (cl _ hw).1).elim
  · refine (H1.write h hS8 hJ (hdf2.trans hmp.2.2.symm) hk12 hW (fun q hq ↦ ?_) fun i hi hij ↦ ?_).congr fun j _ ↦ hg j
    · rcases hq with hq | hq
      · exact .inl (.inr (.inr (hsc _ hq).2))
      · obtain ⟨i, h1, h2, h3⟩ := chunk q hq
        exact .inr ⟨i, h1, by omega, h3⟩
    · refine wordAt_zero_iff.mpr fun j hj ↦ ?_
      have e : g 182 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j = reg st1.data .rdi + BitVec.ofNat 64
          (8 * (i - 65536 * t) + j) := by
        rw [eDi, add_ofNat_add, add_ofNat_add]
        congr 2
        omega
      have hin : InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rdi + BitVec.ofNat 64
          (8 * (i - 65536 * t) + j)) :=
        inR _ (by rw [eDx]; omega)
      have hb := hz (8 * (i - 65536 * t) + j) (by rw [List.length_replicate, eDx]; omega)
      rw [e, hs2 _ fun hx ↦ (lo (cl _ hin).2).2.2 (hsc _ hx).2]
      refine hb.trans ?_
      rw [List.getElem_replicate, eSi]
      rfl

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D2.memset_step

end ProverAsm.Layout.X64.Build.D2
