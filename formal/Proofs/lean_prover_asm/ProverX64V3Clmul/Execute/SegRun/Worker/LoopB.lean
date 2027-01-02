module

public import ProverX64V3Clmul.Execute.SegRun.Worker.LoopA

/-!
# The segment worker (x86-64): `start(b)`'s cursors

The second block's loops write `start(b)`'s cursors, which the segment does not read; the proof
tracks only that their writes stay in the block, apart from `start(a)`'s, whose cursors stay
(`filled_apart`).

- `alloc2_step`: after `malloc` of the block, a stop on a null pointer, else the vector loop (eight
  cursors or more) or the scalar loop from entry `0`;
- `vec2_step`, `one2_step`: the loops, then `Prediction::args`' call (`PpA`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-- `n * 8` as `8 n`. -/
theorem ofNat_mul8 {n : Nat} (h : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), show 8 % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, Nat.mul_comm]

section
variable [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **`start(a)`'s cursors stay** under a leaf of `start(b)`'s loops: it writes the frame and a
window of `start(b)`'s block, apart from `start(a)`'s. -/
theorem filled_apart (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {F : Nat → Cell} {d d' : MachineData} {a b : BitVec 64}
    (h : Mid c cc σ' bl [(b, c.blk), (a, c.blk)] F d) (hap : Apart b c.blk a c.blk) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {o sz : Nat}
    (h17 : env.regions[17]? = some (b + BitVec.ofNat 64 o, sz)) (hle : o + sz ≤ c.blk)
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, 0, frameSize), (17, 0, sz)])) {k : Nat}
    (hf : Filled c d.dmem a k c.nn) : Filled c d'.dmem a k c.nn := by
  have hqa : (a, c.blk) ∈ [(b, c.blk), (a, c.blk)] ++ doneBlocks bl c.lo cc := by simp
  have hqb : (b, c.blk) ∈ [(b, c.blk), (a, c.blk)] ++ doneBlocks bl c.lo cc := by simp
  have hnwa := (h.rt.handed _ hqa).2.1
  have hnwb := (h.rt.handed _ hqb).2.1
  unfold NoWrap at hnwa hnwb
  simp only at hnwa hnwb
  unfold Apart at hap
  refine hf.keep fun i hi ↦ hs _ fun hin ↦ ?_
  have hib : i < c.blk := by simp only [Call.blk]; omega
  rcases inLim_win hin with hin | ⟨b', n, hb', j, hj, hje⟩
  · obtain ⟨-, hr⟩ := frame_write he h0 hin
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    exact Fr.heapish_not_clean (h.rt.heapish hqa i hib) he.ok.frame_clean ht hte
  · rw [h17] at hb'
    cases hb'
    have := congrArg BitVec.toNat hje
    rw [toNat_add_ofNat _ _ (by omega), addr_add, toNat_add_ofNat _ _ (by omega)] at this
    omega


/-- **A block's entries stay** under a leaf that writes only the frame. -/
theorem filled_frame (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    {a : BitVec 64} (hq : (a, c.blk) ∈ xb) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) {k m : Nat} (hm : m ≤ c.nn)
    (hf : Filled c d.dmem a k m) : Filled c d'.dmem a k m := by
  have hqa : (a, c.blk) ∈ xb ++ doneBlocks bl c.lo cc := List.mem_append_left _ hq
  refine hf.keep fun i hi ↦ hs _ fun hin ↦ ?_
  have hib : i < c.blk := by simp only [Call.blk]; omega
  obtain ⟨-, hr⟩ := frame_write he h0 hin
  obtain ⟨t, ht, hte⟩ := inRange_addr hr
  exact Fr.heapish_not_clean (h.rt.heapish hqa i hib) he.ok.frame_clean ht hte

end

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [Host] in
theorem vec2_ro : vec2.ro = roRs ++ [15, 16] := rfl
omit [Host] in
theorem one2_ro : one2.ro = roRs ++ [15, 16] := rfl

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- An equality test (`cmp`, `je`). -/
theorem cond_eqf [Host] {E : Env} {a b : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W64 a b).eval E = bb) : a.eval E = b.eval E ↔ bb = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- **`PpA` from the second block's loops' end**: both blocks live, `start(a)`'s filled. -/
theorem ppA_of (he : c.Entry) {A : Cut2} {sz : Nat} (hdir : A.dirty = lim0) {j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) {cc : Nat} (hlo : c.lo ≤ cc)
    (hhi : cc < c.hi) (hg : Ghosts c g cc) (hbg : BaseG c g) (hdf : st.data.df = false)
    {σ' : RtState}
    {bl : Nat → List Region}
    (hmid : Mid c cc σ' bl [(g 42, c.blk), (g 41, c.blk)] (F0 c) st'.data) (hpg : PredG c g)
    (hsp : SpillG c g) (hpos : 0 < c.nn) (h41 : g 41 ≠ 0) (h42 : g 42 ≠ 0)
    (hfil : Filled c st'.data.dmem (g 41) (c.ka cc) c.nn) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + preArgs.i))
    (hok : edgeOk2 [] A preArgs 15 S (limW sz) = true)
    (hcv : lim0.all (covered [] [] A preArgs) = true)
    (hwin : ∀ a, InLim (A.envAt k g st.data) [(17, 0, sz)] a → c.fr.Heapish a) :
    At2 k c.m0 frameSize c.Out (heap c 8) preArgs (PpA c) g st' := by
  have hgg : gOf [] (A.envAt k g st.data) = g := rfl
  have hB := hA.next (B := preArgs) (σ := []) (P' := PpA c) (H' := heap c 8) hm hpc hok
    (fresh_pv he rfl rfl rfl hbg hg hmid.kept)
    (aliases_preArgs hg rfl (by
      show (preArgs.regions g)[15]? = _
      rw [Cut.regions_get]; rfl) (fun _ ↦ rfl))
    (fun q hq ↦ by
      simp only [preArgs, List.mem_singleton] at hq
      subst hq
      show (g 39).toNat < _
      rw [hpg.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpg.nlt; omega)]
      exact hpg.nlt)
    (cov_loop hdir (fun a h ↦ covered_all (fun _ _ ↦ rfl) hcv h) hwin)
    ⟨cc, _, ⟨hlo, hhi, hg, hm.df.trans hdf, σ', bl, hmid⟩, hpg, hsp,
      .inr ⟨hpos, h41, h42, rfl, hfil⟩⟩
  exact hB


omit [GPowTable T] [SharedGPowTable T] in
/-- The ghosts an edge into one of `start(b)`'s loops keeps. -/
theorem keep_b {σ : List (Nat × Sym)} {E : Env} {g : Nat → BitVec 64} (hv : E.vars = g)
    (h : ∀ j ∈ [39, 41, 42, 47, 48, 106, 107, 108, 109, 110, 111], σ.lookup j = none)
    (hpg : PredG c g) (hlg : LoopG c g) (hsp : SpillG c g) :
    PredG c (gOf σ E) ∧ LoopG c (gOf σ E) ∧ SpillG c (gOf σ E) ∧ gOf σ E 41 = g 41 ∧
      gOf σ E 42 = g 42 := by
  have k : ∀ j ∈ [39, 41, 42, 47, 48, 106, 107, 108, 109, 110, 111], gOf σ E j = g j :=
    fun j hj ↦ by rw [gOf_none (h j hj), hv]
  exact ⟨⟨(k 39 (by simp)).trans hpg.n, hpg.nlt, (k 108 (by simp)).trans hpg.nf,
      (k 109 (by simp)).trans hpg.dnf, (k 110 (by simp)).trans hpg.fp,
      (k 111 (by simp)).trans hpg.stride⟩,
    ⟨(k 47 (by simp)).trans hlg.steps, (k 48 (by simp)).trans hlg.curs⟩,
    ⟨(k 106 (by simp)).trans hsp.fp, (k 107 (by simp)).trans hsp.stride⟩,
    k 41 (by simp), k 42 (by simp)⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **The aliases of `start(b)`'s loops**: the windows at entry ghost `ix` of the steps, the
cursors and the block (ghost 42). -/
theorem aliases_b {B : Cut2} {w sz ix : Nat} (hrs : B.rs = entryRs ++ envRs ++ winRs w sz)
    (hal : B.aliases = [bwinA, bwinA1] ++ winAl 42 (.var ix)) {g : Nat → BitVec 64} {cc : Nat}
    (hg : Ghosts c g cc) {d : MachineData}
    (h1 : g w = g 47 + g ix * 8#64) (h2 : g (w + 1) = g 48 + g ix * 8#64)
    (h3 : g (w + 2) = g 42 + g ix * 8#64) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) =
      (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  refine aliases_loop hal hg (by
    show (B.regions g)[10]? = _
    rw [seg_regions (win_take hrs) g (by decide)]; rfl) (fun _ ↦ rfl) fun q hq ↦ ?_
  simp only [winAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have z : BitVec.ofInt 64 0 = 0#64 := rfl
  rcases hq with rfl | rfl | rfl
  · rw [Env.base_eq (win_get hrs g (i := 0) (by decide)), at8, eval_addm8, z, BitVec.add_zero,
      Nat.add_zero, h1]
    rfl
  · rw [Env.base_eq (win_get hrs g (i := 1) (by decide)), at8, eval_addm8, z, BitVec.add_zero, h2]
    rfl
  · rw [Env.base_eq (win_get hrs g (i := 2) (by decide)), at8, eval_addm8, z, BitVec.add_zero, h3]
    rfl

/-- **After `malloc` of `start(b)`'s block**: a stop on a null pointer; else `start(b)`'s vector
loop from its start with eight cursors or more, its scalar loop with fewer. -/
theorem alloc2_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c 5) alloc2 (Pa2 c) g st) :
    Goal k ρ c 5 g st := by
  obtain ⟨cc, xb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, hsp, hpos, h41, hfil, hblk⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokV, hcvV, hokO, hcvO⟩ := ok_alloc2
  set E := alloc2.envAt k g st.data with hE
  have h0 := region0 (B := alloc2) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  refine At2.walkE hρ.ok hp hA (hρ.cut15 he hA rfl rfl (by decide) hg hhi) wAlloc2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc0, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (stop_leaf he hρ hp (B := alloc2) rfl hA hm ok_loop2 ok_abort.2.1 (by decide) hpc
      ((hblk.resolve_right fun h ↦ h.1 (nz_null (E := E) (x := .var 42) (v := g 42) rfl hc0.1)).2.2)).monoR
      fun _ h ↦ .inl (.inr h)
  all_goals
    have h42 : g 42 ≠ 0 := fun h0' ↦ absurd ((nz_eval (E := E) (x := .var 42) (n := 0)
      (by show g 42 = _; rw [h0']; rfl) (by decide)).symm.trans hc.2.1) (by decide)
    obtain ⟨hxb, hap⟩ : xb = [(g 42, c.blk), (g 41, c.blk)] ∧ Apart (g 42) c.blk (g 41) c.blk := by
      rcases hblk with ⟨h, -, -⟩ | ⟨-, h, hap⟩
      · exact absurd h h42
      · exact ⟨h, hap⟩
    subst hxb
  · -- the vector loop from entry 0
    have hm : Match E wAlloc2.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vec2.i) := hpc
    set σ := ((53, .lit 0) :: win2 54 (.lit 0) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    obtain ⟨hpg', hlg', hsp', g41, g42⟩ := keep_b (σ := σ) (E := E) rfl (by decide) hpg hlg hsp
    set g' := gOf σ E with hg'
    have g53 : g' 53 = 0#64 := rfl
    have g54 : g' 54 = c.hd.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 47 + 0#64 * 8#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]; rfl
    have g55 : g' 55 = c.hc.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 48 + 0#64 * 8#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]; rfl
    have g56 : g' 56 = g' 42 + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 42 + 0#64 * 8#64 = _; rw [g42]; rfl
    have h8 : 8 ≤ c.nn := (cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mpr rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hw : WinOk c g' 54 64 (g' 42) (8 * 0) :=
      ⟨⟨g54, g55, g56⟩, by simp only [Call.blk]; omega, by decide⟩
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hokV)
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hP : Pv2 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41, g42]; exact hmid'⟩, hpg', hlg',
        hsp', h8, by rw [g41]; exact h41, by rw [g42]; exact h42, by rw [g41, g42]; exact hap,
        by rw [g41]; exact filled_frame he hmid (List.mem_cons_of_mem _ (List.mem_singleton_self _)) h0 hs (Nat.le_refl _) hfil,
        by rw [g53]; rfl, by rw [g53]; simp; omega, by rw [g53]; exact hw.win⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 6) vec2 (Pv2 c) g' st' :=
      hA.next hm hpc hokV
        (fresh_win he vec2_rs vec2_ro rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g42]; exact List.mem_cons_self ..)
          hmid'.kept)
        (aliases_b vec2_rs rfl hg2 (by rw [g53, g54, hlg'.steps]; rfl) (by rw [g53, g55, hlg'.curs]; rfl)
          (by rw [g53, g56]; rfl))
        (fun q hq ↦ by
          simp only [vec2, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvV fun _ h ↦ h) hP
    exact .done _ (.inr ⟨6, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)
  · -- the scalar loop from entry 0
    have hm : Match E wAlloc2.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one2.i) := hpc
    set σ := ((57, .lit 0) :: win2 58 (.lit 0) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    obtain ⟨hpg', hlg', hsp', g41, g42⟩ := keep_b (σ := σ) (E := E) rfl (by decide) hpg hlg hsp
    set g' := gOf σ E with hg'
    have g57 : g' 57 = 0#64 := rfl
    have g58 : g' 58 = c.hd.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 47 + 0#64 * 8#64 = _; rw [show E.vars 47 = g 47 from rfl, hlg.steps]; rfl
    have g59 : g' 59 = c.hc.ptr + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 48 + 0#64 * 8#64 = _; rw [show E.vars 48 = g 48 from rfl, hlg.curs]; rfl
    have g60 : g' 60 = g' 42 + BitVec.ofNat 64 (8 * 0) := by
      show E.vars 42 + 0#64 * 8#64 = _; rw [g42]; rfl
    have h8 : c.nn < 8 := Nat.lt_of_not_le fun h ↦
      absurd ((cond_ge8 (E := E) (j := 39) hpg.n hn64 hc.1).mp h) (by decide)
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hw : WinOk c g' 58 8 (g' 42) (8 * 0) :=
      ⟨⟨g58, g59, g60⟩, by simp only [Call.blk]; omega, by decide⟩
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hokO)
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hP : Po2 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41, g42]; exact hmid'⟩, hpg', hlg',
        hsp', by rw [g41]; exact h41, by rw [g42]; exact h42, by rw [g41, g42]; exact hap,
        by rw [g41]; exact filled_frame he hmid (List.mem_cons_of_mem _ (List.mem_singleton_self _)) h0 hs (Nat.le_refl _) hfil,
        by rw [g57]; simpa using hpos, by rw [g57]; exact hw.win⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 7) one2 (Po2 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one2_rs one2_ro rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g42]; exact List.mem_cons_self ..)
          hmid'.kept)
        (aliases_b one2_rs rfl hg2 (by rw [g57, g58, hlg'.steps]; rfl) (by rw [g57, g59, hlg'.curs]; rfl)
          (by rw [g57, g60]; rfl))
        (fun q hq ↦ by
          simp only [one2, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (covered_cov (fun _ _ ↦ rfl) hcvO fun _ h ↦ h) hP
    exact .done _ (.inr ⟨7, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)


/-- **`start(b)`'s vector loop**: eight cursors written, then the next eight, the scalar loop for
the rest, or `Prediction::args`' call. -/
theorem vec2_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c 6) vec2 (Pv2 c) g st) :
    Goal k ρ c 6 g st := by
  obtain ⟨cc, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, hsp, h8, h41, h42, hap, hfil, hi8,
    hilt, hwin⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokV, hcvV, hokA, hcvA, hokO, hcvO⟩ := ok_vec2
  set E := vec2.envAt k g st.data with hE
  have h0 := region0 (B := vec2) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  set i := (g 53).toNat with hi
  have hwo : WinOk c g 54 64 (g 42) (8 * i) := ⟨hwin, by simp only [Call.blk]; omega, by decide⟩
  have h17 : E.regions[17]? = some (g 42 + BitVec.ofNat 64 (8 * i), 64) := by
    show (vec2.regions g)[15 + 2]? = _
    rw [win_get vec2_rs g (by decide), hwin.blk]
  have hq : (g 42, c.blk) ∈ [(g 42, c.blk), (g 41, c.blk)] := by simp
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have e39 : E.vars 39 = BitVec.ofNat 64 c.nn := hpg.n
  have eFl : (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E =
      BitVec.ofNat 64 (8 * (c.nn / 8)) := eval_nFloor e39 hn60
  have e8 : (Sym.bin .add .W64 (.lit 8) (.var 53)).eval E = BitVec.ofNat 64 (i + 8) := by
    show 8#64 + g 53 = _
    rw [show g 53 = BitVec.ofNat 64 i by rw [hi, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
  have hwin' := win_heapish hmid.rt hq hwo.le hwo.pos h17
  -- after a leaf: `Mid`, `start(a)`'s cursors
  have after : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      writesWithin S (limW 64) = true →
      Mid c cc σ' bl [(g 42, c.blk), (g 41, c.blk)] (F0 c) st'.data ∧
        Filled c st'.data.dmem (g 41) (c.ka cc) c.nn := fun {st'} {S} hm hW ↦ by
    have hs := hm.sameOutside_within hA.wf hW
    exact ⟨hmid.leaf_win he hlo hhi (hk hm) h0 h17 hq
      (fun j hj ↦ ⟨8 * i + j, by simp only [Call.blk]; omega, addr_add _ _ _⟩) hs,
      filled_apart he hmid hap h0 h17 hwo.le hs hfil⟩
  refine At2.walkE hρ.ok hp hA (hρ.cutW he hA vec2_rs rfl (by decide) hg hhi hmid hwo hq) wVec2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next eight
    have hm : Match E wVec2.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + vec2.i) := hpc
    have hne : i + 8 ≠ 8 * (c.nn / 8) := fun h ↦ by
      have := (cond_neq hc.1).mp (by rw [eFl, e8, h])
      exact absurd this (by decide)
    have hW := edgeOk2_within hokV
    obtain ⟨hmid', hfil'⟩ := after hm hW
    set σ := ((53, .bin .add .W64 (.lit 8) (.var 53)) :: win2 54 (.bin .add .W64 (.lit 8) (.var 53)) :
      List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    obtain ⟨hpg', hlg', hsp', g41, g42⟩ := keep_b (σ := σ) (E := E) rfl (by decide) hpg hlg hsp
    set g' := gOf σ E with hg'
    have hm8 : BitVec.ofNat 64 (i + 8) * 8#64 = BitVec.ofNat 64 (8 * (i + 8)) :=
      ofNat_mul8 (by omega)
    have g53 : g' 53 = BitVec.ofNat 64 (i + 8) := e8
    have g53n : (g' 53).toNat = i + 8 := by
      rw [g53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g54 : g' 54 = c.hd.ptr + BitVec.ofNat 64 (8 * (i + 8)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 47)
        (.bin .mul .W64 (.bin .add .W64 (.lit 8) (.var 53)) (.lit 8))) rfl, eval_addm8, e8, hm8]
      show g 47 + _ = _
      rw [hlg.steps]
    have g55 : g' 55 = c.hc.ptr + BitVec.ofNat 64 (8 * (i + 8)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 48)
        (.bin .mul .W64 (.bin .add .W64 (.lit 8) (.var 53)) (.lit 8))) rfl, eval_addm8, e8, hm8]
      show g 48 + _ = _
      rw [hlg.curs]
    have g56 : g' 56 = g' 42 + BitVec.ofNat 64 (8 * (i + 8)) := by
      rw [g42, hg', gOf_some (e := .bin .add .W64 (.var 42)
        (.bin .mul .W64 (.bin .add .W64 (.lit 8) (.var 53)) (.lit 8))) rfl, eval_addm8, e8, hm8]
      rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hw : WinOk c g' 54 64 (g' 42) (8 * (i + 8)) :=
      ⟨⟨g54, g55, g56⟩, by simp only [Call.blk]; omega, by decide⟩
    have hP : Pv2 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41, g42]; exact hmid'⟩, hpg', hlg',
        hsp', h8, by rw [g41]; exact h41, by rw [g42]; exact h42, by rw [g41, g42]; exact hap,
        by rw [g41]; exact hfil', by rw [g53n]; omega, by rw [g53n]; omega,
        by rw [g53n]; exact hw.win⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 6) vec2 (Pv2 c) g' st' :=
      hA.next hm hpc hokV
        (fresh_win he vec2_rs vec2_ro rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g42]; exact List.mem_cons_self ..)
          hmid'.kept)
        (aliases_b vec2_rs rfl hg2 (by rw [g53, hm8, g54, hlg'.steps])
          (by rw [g53, hm8, g55, hlg'.curs]) (by rw [g53, hm8, g56]))
        (fun q hq ↦ by
          simp only [vec2, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (cov_loop rfl (fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvV h) hwin') hP
    refine .done _ (.inr ⟨6, _, hB, μ_inner (by decide) (by decide) (by decide) (by decide) rfl
      (hkeep 26 (by decide)) ?_⟩)
    show 2 ^ 64 - (g' 53).toNat < 2 ^ 64 - (g 53).toNat
    rw [g53n, ← hi]
    omega
  · -- `Prediction::args`' call: `n` a multiple of eight, all written
    have hm : Match E wVec2.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + preArgs.i) := hpc
    obtain ⟨hmid', hfil'⟩ := after hm (edgeOk2_within hokA)
    exact .done _ (.inr ⟨8, _, ppA_of he rfl hA hlo hhi hg hbg hdf hmid' hpg hsp (by omega)
      h41 h42 hfil' hm hpc hokA hcvA hwin', μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl⟩)
  · -- the scalar loop from `8 ⌊n / 8⌋`
    have hm : Match E wVec2.S2 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one2.i) := hpc
    have hend : i + 8 = 8 * (c.nn / 8) := by
      have := (cond_neq hc.2.1).mpr rfl
      rw [eFl, e8] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), eq_comm] at this
    have hfl : 8 * (c.nn / 8) ≠ c.nn := fun h ↦ by
      have := (cond_eqf hc.1).mp
        (by show E.vars 39 = _; rw [e39, eFl, h])
      exact absurd this (by decide)
    obtain ⟨hmid', hfil'⟩ := after hm (edgeOk2_within hokO)
    set j := 8 * (c.nn / 8) with hj
    set σ := ((57, nFloorS) :: win2 58 nFloorS : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    obtain ⟨hpg', hlg', hsp', g41, g42⟩ := keep_b (σ := σ) (E := E) rfl (by decide) hpg hlg hsp
    set g' := gOf σ E with hg'
    have hm8 : BitVec.ofNat 64 j * 8#64 = BitVec.ofNat 64 (8 * j) := ofNat_mul8 (by omega)
    have g57 : g' 57 = BitVec.ofNat 64 j := eFl
    have g57n : (g' 57).toNat = j := by
      rw [g57, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g58 : g' 58 = c.hd.ptr + BitVec.ofNat 64 (8 * j) := by
      show E.vars 47 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hm8, show E.vars 47 = g 47 from rfl, hlg.steps]
    have g59 : g' 59 = c.hc.ptr + BitVec.ofNat 64 (8 * j) := by
      show E.vars 48 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hm8, show E.vars 48 = g 48 from rfl, hlg.curs]
    have g60 : g' 60 = g' 42 + BitVec.ofNat 64 (8 * j) := by
      show E.vars 42 + (Sym.bin .and .W64 (.var 39) (.lit 1152921504606846968)).eval E * 8#64 = _
      rw [eFl, hm8, g42]
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hw : WinOk c g' 58 8 (g' 42) (8 * j) :=
      ⟨⟨g58, g59, g60⟩, by simp only [Call.blk]; omega, by decide⟩
    have hP : Po2 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41, g42]; exact hmid'⟩, hpg', hlg',
        hsp', by rw [g41]; exact h41, by rw [g42]; exact h42, by rw [g41, g42]; exact hap,
        by rw [g41]; exact hfil', by rw [g57n]; omega, by rw [g57n]; exact hw.win⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 7) one2 (Po2 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one2_rs one2_ro rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g42]; exact List.mem_cons_self ..)
          hmid'.kept)
        (aliases_b one2_rs rfl hg2 (by rw [g57, hm8, g58, hlg'.steps])
          (by rw [g57, hm8, g59, hlg'.curs]) (by rw [g57, hm8, g60]))
        (fun q hq ↦ by
          simp only [one2, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (cov_loop rfl (fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvO h) hwin') hP
    exact .done _ (.inr ⟨7, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)

/-- **`start(b)`'s scalar loop**: cursor `i` written, then the next, or `Prediction::args`' call
after the last. -/
theorem one2_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c 7) one2 (Po2 c) g st) :
    Goal k ρ c 7 g st := by
  obtain ⟨cc, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hlg, hsp, h41, h42, hap, hfil, hilt,
    hwin⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokO, hcvO, hokA, hcvA⟩ := ok_one2
  set E := one2.envAt k g st.data with hE
  have h0 := region0 (B := one2) rfl hA
  have hn60 := hpg.nlt
  have hn64 : c.nn < 2 ^ 64 := by omega
  set i := (g 57).toNat with hi
  have hwo : WinOk c g 58 8 (g 42) (8 * i) := ⟨hwin, by simp only [Call.blk]; omega, by decide⟩
  have h17 : E.regions[17]? = some (g 42 + BitVec.ofNat 64 (8 * i), 8) := by
    show (one2.regions g)[15 + 2]? = _
    rw [win_get one2_rs g (by decide), hwin.blk]
  have hq : (g 42, c.blk) ∈ [(g 42, c.blk), (g 41, c.blk)] := by simp
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have e39 : E.vars 39 = BitVec.ofNat 64 c.nn := hpg.n
  have e1 : (Sym.bin .add .W64 (.var 57) (.lit 1)).eval E = BitVec.ofNat 64 (i + 1) := by
    show g 57 + 1#64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hi]
  have hwin' := win_heapish hmid.rt hq hwo.le hwo.pos h17
  have after : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      writesWithin S (limW 8) = true →
      Mid c cc σ' bl [(g 42, c.blk), (g 41, c.blk)] (F0 c) st'.data ∧
        Filled c st'.data.dmem (g 41) (c.ka cc) c.nn := fun {st'} {S} hm hW ↦ by
    have hs := hm.sameOutside_within hA.wf hW
    exact ⟨hmid.leaf_win he hlo hhi (hk hm) h0 h17 hq
      (fun j hj ↦ ⟨8 * i + j, by simp only [Call.blk]; omega, addr_add _ _ _⟩) hs,
      filled_apart he hmid hap h0 h17 hwo.le hs hfil⟩
  refine At2.walkE hρ.ok hp hA (hρ.cutW he hA one2_rs rfl (by decide) hg hhi hmid hwo hq) wOne2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next cursor
    have hm : Match E wOne2.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + one2.i) := hpc
    have hne : i + 1 ≠ c.nn := fun h ↦ by
      have := (cond_neq hc.1).mp (by rw [show (Sym.var 39).eval E = E.vars 39 from rfl, e39, e1, h])
      exact absurd this (by decide)
    obtain ⟨hmid', hfil'⟩ := after hm (edgeOk2_within hokO)
    set σ := ((57, inc 57) :: win2 58 (inc 57) : List (Nat × Sym)) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    obtain ⟨hpg', hlg', hsp', g41, g42⟩ := keep_b (σ := σ) (E := E) rfl (by decide) hpg hlg hsp
    set g' := gOf σ E with hg'
    have hm8 : BitVec.ofNat 64 (i + 1) * 8#64 = BitVec.ofNat 64 (8 * (i + 1)) :=
      ofNat_mul8 (by omega)
    have g57 : g' 57 = BitVec.ofNat 64 (i + 1) := e1
    have g57n : (g' 57).toNat = i + 1 := by
      rw [g57, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g58 : g' 58 = c.hd.ptr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 47)
        (.bin .mul .W64 (.bin .add .W64 (.var 57) (.lit 1)) (.lit 8))) rfl, eval_addm8, e1, hm8]
      show g 47 + _ = _
      rw [hlg.steps]
    have g59 : g' 59 = c.hc.ptr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [hg', gOf_some (e := .bin .add .W64 (.var 48)
        (.bin .mul .W64 (.bin .add .W64 (.var 57) (.lit 1)) (.lit 8))) rfl, eval_addm8, e1, hm8]
      show g 48 + _ = _
      rw [hlg.curs]
    have g60 : g' 60 = g' 42 + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [g42, hg', gOf_some (e := .bin .add .W64 (.var 42)
        (.bin .mul .W64 (.bin .add .W64 (.var 57) (.lit 1)) (.lit 8))) rfl, eval_addm8, e1, hm8]
      rfl
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hw : WinOk c g' 58 8 (g' 42) (8 * (i + 1)) :=
      ⟨⟨g58, g59, g60⟩, by simp only [Call.blk]; omega, by decide⟩
    have hP : Po2 c g' st'.data :=
      ⟨cc, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, by rw [g41, g42]; exact hmid'⟩, hpg', hlg',
        hsp', by rw [g41]; exact h41, by rw [g42]; exact h42, by rw [g41, g42]; exact hap,
        by rw [g41]; exact hfil', by rw [g57n]; omega, by rw [g57n]; exact hw.win⟩
    have hB : At2 k c.m0 frameSize c.Out (heap c 7) one2 (Po2 c) g' st' :=
      hA.next hm hpc hokO
        (fresh_win he one2_rs one2_ro rfl hbg2 hg2 hhi hw hmid'.rt (by rw [g42]; exact List.mem_cons_self ..)
          hmid'.kept)
        (aliases_b one2_rs rfl hg2 (by rw [g57, hm8, g58, hlg'.steps])
          (by rw [g57, hm8, g59, hlg'.curs]) (by rw [g57, hm8, g60]))
        (fun q hq ↦ by
          simp only [one2, List.mem_singleton] at hq
          subst hq
          show (g' 39).toNat < _
          rw [hpg'.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
          exact hn60)
        (cov_loop rfl (fun a h ↦ covered_all (fun _ _ ↦ rfl) hcvO h) hwin') hP
    refine .done _ (.inr ⟨7, _, hB, μ_inner (by decide) (by decide) (by decide) (by decide) rfl
      (hkeep 26 (by decide)) ?_⟩)
    show 2 ^ 64 - (g' 57).toNat < 2 ^ 64 - (g 57).toNat
    rw [g57n, ← hi]
    omega
  · -- `Prediction::args`' call after the last
    have hm : Match E wOne2.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + preArgs.i) := hpc
    obtain ⟨hmid', hfil'⟩ := after hm (edgeOk2_within hokA)
    exact .done _ (.inr ⟨8, _, ppA_of he rfl hA hlo hhi hg hbg hdf hmid' hpg hsp (by omega)
      h41 h42 hfil' hm hpc hokA hcvA hwin', μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) rfl⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
