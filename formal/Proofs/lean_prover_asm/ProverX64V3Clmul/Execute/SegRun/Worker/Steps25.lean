module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Streams
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The segment worker (x86-64): after `Prediction::own` (node 25)

`postOwn_step`: from `postOwn`, a stop (the streams' copy's size overflows), the streams' `malloc`
(`mallocS`, its result `PmS`) or, with no streams to copy, `cntS` (`PcN`). Both write the
segment's words (`SegG`: `next` and `par_lo`) and the streams' count (`n_s`).

- `seg_base`, `seg_clean16R`: the later cuts' closures' regions and their cleanliness;
- `run_loads`, `ns_eval`, `plo_val`, `segG_of`: what the leaves read and compute.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The later cuts' regions -/

section
variable {T : Type} [Host] {k : Nat}

/-- A later cut's closure region `r` (below 15) is the head's. -/
theorem seg_base {B : Cut2} (hrs : B.rs.take 16 = segRs) (g : Nat → BitVec 64) (d : MachineData)
    {r : Nat} (hr : r < 15) {b : BitVec 64} {n : Nat}
    (h : (head0.regions g)[r]? = some (b, n)) : (B.envAt k g d).base r = b :=
  Env.base_eq (show (B.regions g)[r]? = _ by rw [seg_regions (segRs_take15 hrs) g hr]; exact h)

variable [Kraken.Labels] {c : Call T}

/-- **A later cut's regions are clean**: the head's and the page pointers' `Vec`. -/
theorem seg_clean16R (he : c.Entry) {B : Cut2} (hrs : B.rs = segRs) {g : Nat → BitVec 64}
    (hb : BaseG c g) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      c.fr.Clean b n := fun r b n hr ↦ by
  have hrs16 : B.rs.take 16 = segRs := by rw [hrs]; rfl
  have hr16 : r < 16 := by
    have := regions_lt (B := B.toCut) hr
    rw [hrs] at this
    simpa [segRs, entryRs, envRs] using this
  rcases Nat.lt_or_ge r 15 with h15 | h15
  · exact (seg_clean he hb hg hcc (b := b) (n := n) (by
      rw [← seg_regions (segRs_take15 hrs16) g h15]; exact hr)).1
  · have : r = 15 := by omega
    subst this
    have h' : (B.regions g)[15]? = some (g 32, 24) := segRs_get15 hrs16 g
    change (B.regions g)[15]? = _ at hr
    rw [h', Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [hg.pv]
    exact he.read_clean Call.pv_mem

end

/-! ## What the leaves read -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The run's streams' and counts' `Vec`s' words**, read through regions 13 and 14. -/
theorem run_loads (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (hcc : cc < c.hi) {E : Env} (hm : E.mem0 = d.dmem) (h13 : E.base 13 = c.E.sv)
    (h14 : E.base 14 = c.E.cv) :
    E.load 13 16 8 = BitVec.ofNat 64 c.s.2.1.streams.size ∧ E.load 13 8 8 = c.hs.ptr ∧
      E.load 14 16 8 = BitVec.ofNat 64 c.pcs := by
  have Ws : ∀ {o n v : Nat}, o + n ≤ 24 → WordAt c.m0.dmem (c.E.sv + BitVec.ofNat 64 o) n v →
      E.load 13 o n = BitVec.ofNat 64 v := fun ho hw ↦
    load_of h13 (by rw [hm]; exact h.word he hcc Call.sv_mem ho hw)
  have Wc : ∀ {o n v : Nat}, o + n ≤ 24 → WordAt c.m0.dmem (c.E.cv + BitVec.ofNat 64 o) n v →
      E.load 14 o n = BitVec.ofNat 64 v := fun ho hw ↦
    load_of h14 (by rw [hm]; exact h.word he hcc Call.cv_mem ho hw)
  refine ⟨Ws (o := 16) (by decide) he.streams.2.2.1, ?_, Wc (o := 16) (by decide) he.counts.2.2.1⟩
  rw [Ws (o := 8) (by decide) he.streams.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [GPowTable T] [SharedGPowTable T] in
/-- **`n_s`**, the streams the worker copies: `min(n, streams.len())`. -/
theorem ns_eval {E : Env} (h39 : E.vars 39 = BitVec.ofNat 64 c.nn)
    (hl : E.load 13 16 8 = BitVec.ofNat 64 c.s.2.1.streams.size)
    (hsz : c.s.2.1.streams.size < 2 ^ 64) (hn : c.nn < 2 ^ 64) :
    nsS.eval E = BitVec.ofNat 64 c.ns := by
  simp only [nsS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h39]
  rw [show E.load 13 16 8 = _ from hl]
  have hu : (BitVec.ofNat 64 c.nn).ult (BitVec.ofNat 64 c.s.2.1.streams.size) =
      decide (c.nn < c.s.2.1.streams.size) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hsz]
  rw [hu]
  by_cases hlt : c.nn < c.s.2.1.streams.size
  · simp only [hlt, decide_true, ite_true, Call.ns, Nat.min_eq_right (Nat.le_of_lt hlt)]
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, Call.ns,
      Nat.min_eq_left (Nat.le_of_not_lt hlt)]

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
theorem eq32 (x y : BitVec 64) :
    CmpOp.apply .eq .W32 x y = decide (x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]

omit [GPowTable T] [SharedGPowTable T] in
/-- The streams' copy's size check (`n_s > ⌊(2 ^ 63 - 1) / 40⌋` calls `handle_error`) failed. -/
theorem copy_le {E : Env} {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hc : (SBool.and (SBool.not (SBool.cmp .ult .W64 x (.lit 230584300921369395)))
      (SBool.not (SBool.cmp .eq .W64 x (.lit 230584300921369395)))).eval E = false) :
    n ≤ 230584300921369395 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h] at hc
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine Classical.byContradiction fun hge => ?_
  have u : (BitVec.ofNat 64 n).ult 230584300921369395#64 = false := by
    simp only [BitVec.ult, e, decide_eq_false_iff_not]
    exact fun h' ↦ hge (by
      have : (230584300921369395#64 : BitVec 64).toNat = 230584300921369395 := rfl
      omega)
  have q : (BitVec.ofNat 64 n == 230584300921369395#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hq
    have := congrArg BitVec.toNat hq
    rw [e] at this
    exact hge (by rw [this]; decide)
  rw [u, q] at hc
  exact absurd hc (by decide)

omit [GPowTable T] [SharedGPowTable T] in
/-- The streams' copy's size check passes for `n ≤ ⌊(2 ^ 63 - 1) / 40⌋` streams, so the code makes no capacity overflow. -/
theorem copy_fits {E : Env} {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n) (hn : n ≤ 230584300921369395)
    (hc : (SBool.and (SBool.not (SBool.cmp .ult .W64 x (.lit 230584300921369395)))
      (SBool.not (SBool.cmp .eq .W64 x (.lit 230584300921369395)))).eval E = true) : False := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h] at hc
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · have u : (BitVec.ofNat 64 n).ult 230584300921369395#64 = true := by
      simp only [BitVec.ult, e, decide_eq_true_iff]
      exact hlt
    rw [u] at hc
    exact absurd hc (by simp)
  · exact absurd hc (by decide)

/-- **`par_lo`**, as the leaf whose test of its tag is `b` reads it. -/
theorem plo_val (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (hcc : cc < c.hi) {E : Env} (hm : E.mem0 = d.dmem) (h12 : E.base 12 = c.E.plo) {b : Bool}
    (hc : (SBool.not (SBool.cmp .eq .W32 (.load 12 0 4) (.lit 1))).eval E = b) :
    (if b then ploNone else ploSome).eval E =
      BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs) := by
  have W : ∀ {o n v : Nat}, o + n ≤ 8 → WordAt c.m0.dmem (c.E.plo + BitVec.ofNat 64 o) n v →
      E.load 12 o n = BitVec.ofNat 64 v := fun ho hw ↦
    load_of h12 (by rw [hm]; exact h.word he hcc Call.plo_mem ho hw)
  have z : ∀ {n v : Nat}, WordAt c.m0.dmem c.E.plo n v →
      WordAt c.m0.dmem (c.E.plo + BitVec.ofNat 64 0) n v := fun hw ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw
  have ev : (SBool.not (SBool.cmp .eq .W32 (.load 12 0 4) (.lit 1))).eval E =
      !decide ((E.load 12 0 4).toNat % 2 ^ 32 = 1) := by
    simp only [SBool.eval, Sym.eval, eq32, BitVec.toNat_ofNat]
    rfl
  rw [ev] at hc
  rcases he.parLo with ⟨h1, h2⟩ | ⟨t, ht, ht1, hv⟩
  · rw [W (o := 0) (by decide) (z h1)] at hc
    subst hc
    exact W (o := 4) (by decide) h2
  · have hlt := wordAt_lt4 ht
    rw [W (o := 0) (by decide) (z ht), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 2 ^ 64),
      Nat.mod_eq_of_lt hlt] at hc
    have hb : b = true := by rw [← hc]; simp [ht1]
    subst hb
    show BitVec.ofNat 64 4294967295 = _
    rw [hv]
    rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- **The segment's words** `next` and `par_lo` as the leaves compute them. -/
theorem segG_of {E : Env} {cc : Nat} (he : c.Entry) (hcc : cc < c.hi)
    (h106 : E.vars 106 = BitVec.ofNat 64 c.p.at2.fp) (h107 : E.vars 107 = BitVec.ofNat 64 c.p.stride)
    (h31 : E.vars 31 = BitVec.ofNat 64 (c.kb cc))
    (h88 : E.load 9 88 4 = BitVec.ofNat 64 c.p.stride) {g' : Nat → BitVec 64}
    (h140 : g' 140 = next0S.eval E) (h141 : g' 141 = next1S.eval E)
    (h142 : g' 142 = BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs)) :
    SegG c g' cc := by
  have hlen : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hcc he.hi
  have h2 : 2 ≤ c.kb cc := he.two (cc + 1) hlen
  have hfp := wordAt_lt4 he.pred.fp
  have hst := wordAt_lt4 he.pred.stride
  have hB : (fpB.eval E).toNat = fp32 c.p (c.kb cc) := fpB_val h2 h106 h107 h31 hfp hst
  have hlt : fp32 c.p (c.kb cc) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, h142⟩
  · rw [h140]
    apply BitVec.eq_of_toNat_eq
    have hc : (SBool.not (SBool.cmp .ult .W32 fpB (.lit 65537))).eval E =
        !decide (fp32 c.p (c.kb cc) < 65537) := by
      simp only [SBool.eval, Sym.eval, ult32, hB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    show (UnOp.apply .trunc .W32 (if (SBool.not (SBool.cmp .ult .W32 fpB (.lit 65537))).eval E
      then fpB.eval E else BitVec.ofNat 64 65536)).toNat = _
    have hm : max (fp32 c.p (c.kb cc)) ProverAsm.Model.Segments.low < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.max_le.mpr ⟨hlt.le, by decide⟩) (by decide)
    rw [hc, toNat_trunc32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
    by_cases h : fp32 c.p (c.kb cc) < 65537
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Nat.max_eq_right (show fp32 c.p (c.kb cc) ≤ ProverAsm.Model.Segments.low by
        unfold ProverAsm.Model.Segments.low; omega)]
      rfl
    · simp only [h, decide_false, Bool.not_false, ite_true]
      rw [hB, Nat.mod_eq_of_lt hlt, Nat.max_eq_left (show ProverAsm.Model.Segments.low ≤
        fp32 c.p (c.kb cc) by unfold ProverAsm.Model.Segments.low; omega)]
  · rw [h141]
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .add .W32 (E.load 9 88 4) (fpB.eval E)).toNat = _
    rw [toNat_add32, h88, hB, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c.p.stride < 2 ^ 64), Nat.add_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide) :
        (fp32 c.p (c.kb cc) + c.p.stride) % 2 ^ 32 < 2 ^ 64)]

end

/-! ## The step -/

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **After `Prediction::own`**: a stop, the streams' `malloc`'s return (`mallocS`), or with no
streams `cntS`. -/
theorem postOwn_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 25) postOwn (PpO c) g st) : Goal k ρ c 25 g st := by
  obtain ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hR⟩ := ppO_iff.mp hA.p
  have hR' := hR
  unfold OwnR at hR'
  obtain ⟨hpg, hsp, -⟩ := hR'
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hokM0, hokM1, hokN0, hokN1, -⟩ := ok_streams
  obtain ⟨rsp2, rsp5, rdi2, rdi5, -⟩ := ok_streams_regs
  set E := postOwn.envAt k g st.data with hE
  have h0 := region0 (B := postOwn) rfl hA
  have hrs : postOwn.rs.take 16 = segRs := rfl
  have h9 : E.base 9 = c.E.pr := (seg_base hrs g st.data (by decide) rfl).trans hg.pr
  have h12 : E.base 12 = c.E.plo := (seg_base hrs g st.data (by decide) rfl).trans hg.plo
  have h13 : E.base 13 = c.E.sv := (seg_base hrs g st.data (by decide) rfl).trans hg.sv
  have h14 : E.base 14 = c.E.cv := (seg_base hrs g st.data (by decide) rfl).trans hg.cv
  obtain ⟨l13, -, -⟩ := run_loads he hmid hhi rfl h13 h14
  have hstr : E.load 9 88 4 = BitVec.ofNat 64 c.p.stride :=
    (pred_loads he hmid hhi h9 rfl).2.2.2.2.2.1
  have hsz : c.s.2.1.streams.size < 2 ^ 64 := wordAt_lt8 he.streams.2.2.1
  have hn64 : c.nn < 2 ^ 64 := Nat.lt_trans hpg.nlt (by decide)
  have hns : nsS.eval E = BitVec.ofNat 64 c.ns := ns_eval hpg.n l13 hsz hn64
  have hfit : c.ns ≤ 230584300921369395 := Nat.le_trans (Nat.min_le_left _ _) (by have := hρ.copy; omega)
  have hns64 : c.ns < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hsz
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  -- the ghosts a leaf's `σ` (the segment's words, `n_s`, and `x`) does not give
  have keep : ∀ (plo : Sym) (x : List (Nat × Sym)) (j : Nat), j ≠ 128 → j ≠ 140 → j ≠ 141 →
      j ≠ 142 → x.lookup j = none → (σSeg plo ++ x).lookup j = none := by
    intro plo x j h1 h2 h3 h4 hx
    simp only [σSeg, List.cons_append, List.nil_append, List.lookup, beq_eq_false_iff_ne.mpr h1,
      beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4, hx]
  have own1Keep : ∀ j ∈ own1Idx, j ≠ 134 ∧ j ≠ 130 ∧ j ≠ 121 := by unfold own1Idx; decide
  have hdrK : ∀ j ∈ [61, 62, 102, 103], j ≠ 128 ∧ j ≠ 140 ∧ j ≠ 141 ∧ j ≠ 142 ∧ j ≠ 134 ∧
      j ≠ 130 ∧ j ≠ 121 := by decide
  have hseg : ∀ (plo : Sym) (x : List (Nat × Sym)) {g' : Nat → BitVec 64},
      plo.eval E = BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs) →
      (∀ j, j = 140 ∨ j = 141 ∨ j = 142 → g' j = (sv (σSeg plo ++ x) j).eval E) →
      SegG c g' cc := by
    intro plo x g' hplo hv
    exact segG_of he hhi (hsp.fp) (hsp.stride) hg.b hstr (hv 140 (.inl rfl)) (hv 141 (.inr (.inl rfl)))
      ((hv 142 (.inr (.inr rfl))).trans hplo)
  -- no streams: on to `cntS`
  have toCnt : ∀ (plo : Sym) (S : SState) (st' : MachineState),
      plo.eval E = BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs) →
      KeepsG (σSeg plo ++ [(134, .lit 8)]) = true → Match E S st'.data →
      st'.pc = Host.addrOf (k + cntS.i) →
      edgeL (σSeg plo ++ [(134, .lit 8)]) postOwn cntS 16 S lim0 = true → c.ns = 0 →
      At2 k c.m0 frameSize c.Out (heap c 28) cntS (PcN c) (gOf (σSeg plo ++ [(134, .lit 8)]) E)
        st' := by
    intro plo S st' hplo hK hm hpc hok hns0
    have hok' := hok
    simp only [edgeL, Bool.and_eq_true] at hok'
    set σ := σSeg plo ++ [(134, .lit 8)] with hσ
    have hkeep := gOf_keep hK E
    have k' : ∀ j, j ≠ 128 → j ≠ 140 → j ≠ 141 → j ≠ 142 → j ≠ 134 → gOf σ E j = g j :=
      fun j h1 h2 h3 h4 h5 ↦ gOf_none (keep plo _ j h1 h2 h3 h4
        (by simp only [List.lookup, beq_eq_false_iff_ne.mpr h5])) E
    have hg' : Ghosts c (gOf σ E) cc := hg.keep hkeep
    have hpg' : PredG c (gOf σ E) := ⟨(k' 39 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpg.n, hpg.nlt, ?_, ?_, ?_, ?_⟩
    rotate_left
    · exact (k' 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.nf
    · exact (k' 109 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.dnf
    · exact (k' 110 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.fp
    · exact (k' 111 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.stride
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hok'.1)
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hB0 := seg_next (j' := 28) (P' := fun g' d' ↦ (∀ i < 32,
        d'.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PcN c g' d')
      hA hm hpc hok rfl rfl rfl hg' hpg' fun hhdr ↦
        ⟨cc, cb, sb, t0, [], ⟨hlo, hhi, hg', hm.df.trans hdf, σ', bl, hmid'⟩,
          Own1.ofOwn hR (hseg plo _ hplo fun _ _ ↦ rfl) (hns.symm ▸ rfl)
            (fun j hj h1 h2 h3 h4 ↦ k' j h1 h2 h3 h4 (own1Keep j hj).1) hhdr
            (fun q hq _ hi ↦ leaf_off he h0 hs (hmid.blk_off he hq hi))
            (fun _ hi ↦ leaf_off he h0 hs (read_off he Call.group_mem hi)),
          .inl ⟨hns0, rfl, rfl⟩⟩
    exact At2.hdr hA hB0 rfl rfl hdr_postOwn (hdr_post (B := cntS) rfl) fun j hj ↦ by
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hdrK j hj
      exact k' j h1 h2 h3 h4 h5
  -- the streams' `malloc(40 n_s)`
  have toMal : ∀ (plo : Sym) (S : SState) (st1 : MachineState),
      plo.eval E = BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs) →
      KeepsG (σSeg plo ++ [(130, .load 13 8 8)]) = true → Match E S st1.data →
      Stop.Ok E k st1 (.call "malloc" 343) →
      callL (σSeg plo ++ [(130, .load 13 8 8)]) postOwn mallocS 16 S [(.rax, 121)] [] lim0 [] =
        true →
      S.reg .rsp = some (.ptr 0 0) →
      S.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 nsS (.lit 8))
        (.bin .mul .W64 (.bin .mul .W64 nsS (.lit 8)) (.lit 4))) →
      c.ns ≠ 0 → c.ns ≤ 230584300921369395 →
      Eventually ρ.tr (fun st2 ↦ At2 k c.m0 frameSize c.Out (heap c 26) mallocS (PmS c)
        (gC (σSeg plo ++ [(130, .load 13 8 8)]) [(.rax, 121)] [] E st2.data) st2) st1 := by
    intro plo S st1 hplo hK hm hpc hok hrsp hrdi0 hns0 hnsC
    set σ := σSeg plo ++ [(130, .load 13 8 8)] with hσ
    have hok' := hok
    simp only [callL, Bool.and_eq_true] at hok'
    have hw : writesWithin S lim0 = true := by
      have := hok'.1
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hbase : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp,
        show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
      exact BitVec.add_zero _
    have hs := hm.sameOutside_within hA.wf hw
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hPc : RtPre c.rt c.S σ' st1.data ∧ st1.data.df = false :=
      ⟨he.ok.rtPre_call hmid1.rt hbase hmid1.kept.toRel, hm.df.trans hdf⟩
    have hrdi : (reg st1.data .rdi).toNat = 40 * c.ns := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi0]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hns, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hns64, show (8 : Nat) % 2 ^ 64 = 8 from rfl,
        show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega : c.ns * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c.ns * 8 * 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c.ns * 8 + c.ns * 8 * 4 < 2 ^ 64)]
      omega
    have hK' := gC_keep hK (res := [(.rax, 121)]) rfl E
    refine (At2.callR (P' := fun g2 d2 ↦ (∀ i < 32,
        d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PmS c g2 d2) hA hm hpc
      (hρ.malloc σ') ⟨⟨hPc.1, by rw [hrdi]; omega, .of (by rw [hbase]; exact he.base_al) hPc.2⟩, hρ.onStk he hbase⟩ rfl (σ := σ) (res := [(.rax, 121)]) (resM := []) (p := 16) (lim := lim0)
      (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data (fun _ ↦ False)) hok'.1
      fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ ↦ ?_).monoR fun st2 hB ↦
        At2.hdr hA hB rfl rfl hdr_postOwn (hdr_post (B := mallocS) rfl) fun j hj ↦ by
          obtain ⟨h1, h2, h3, h4, -, h5, h6⟩ := hdrK j hj
          show gC σ _ _ E st2.data j = g j
          simp only [gC, List.find?, show ((121 : Nat) == j) = false from by simpa using Ne.symm h6]
          exact gOf_none (keep plo _ j h1 h2 h3 h4
            (by simp only [List.lookup, beq_eq_false_iff_ne.mpr h5])) E
    rw [hrdi] at hal
    have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid1.rt.at'.1 hal.1
    set g2 := gC σ [(.rax, 121)] [] E st2.data with hg2
    have v : ∀ j, j ≠ 121 → g2 j = (sv σ j).eval E := fun j hj ↦ by
      simp only [hg2, gC, List.find?, show ((121 : Nat) == j) = false from by
        simpa using (Ne.symm hj)]
    have k2 : ∀ j, j ≠ 128 → j ≠ 140 → j ≠ 141 → j ≠ 142 → j ≠ 130 → j ≠ 121 → g2 j = g j :=
      fun j h1 h2 h3 h4 h5 h6 ↦ by
        rw [v j h6]
        exact gOf_none (keep plo _ j h1 h2 h3 h4
          (by simp only [List.lookup, beq_eq_false_iff_ne.mpr h5])) E
    have hg' : Ghosts c g2 cc := hg.keep (hK' st2.data)
    have hpg' : PredG c g2 :=
      ⟨(k2 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.n,
        hpg.nlt,
        (k2 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.nf,
        (k2 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          hpg.dnf,
        (k2 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpg.fp,
        (k2 111 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          hpg.stride⟩
    have hrt : ∀ xb, c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) st2.data →
        (∀ b ∈ xb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)) →
        (ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2) →
        InSeg c g2 cc xb (c.x0 cc).1.1.cells st2.data := fun xb hrt hxb hxd ↦
      ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid1.call he hlo hhi hbase (fun _ h ↦ h.elim)
        (fun _ h ↦ h.elim) hal.1 hk12 hrt hxb hxd⟩
    -- the bytes `Own1` reads: off the frame (the leaf), not the runtime's (the call)
    have hblk : ∀ q ∈ sb ++ cb, ∀ i < q.2, st2.data.dmem.get? (q.1 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦
      (Mid.block_same he hmid1 hbase (fun _ h ↦ h.elim) hal.1 hq i hi).trans
        (leaf_off he h0 hs (hmid.blk_off he hq hi))
    have hgrp : ∀ i < 16, st2.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) =
        st.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) := fun i hi ↦
      (clean_call he hmid1.rt hbase hmid1.kept hal.1 (he.read_clean Call.group_mem) hi id).trans
        (leaf_off he h0 hs (read_off he Call.group_mem hi))
    refine ⟨callEff_seg he hmid1.rt hbase hmid1.kept (fun _ h ↦ h.elim) hal.1 hk12
        (fun r b n hr ↦ .inl (seg_clean16R he rfl hbg hg hhi r b n hr)) (fun _ _ _ _ h ↦ h)
        (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
      ?_, fresh2_none (by decide), ?_, ?_, ?_, fun hhdr ↦ ?_⟩
    · intro q hq; cases hq
    · exact seg_aliases hg' (segRs_get10 (B := mallocS) rfl _) (segRs_get15 (B := mallocS) rfl _)
        fun _ ↦ rfl
    · exact seg_bounds hpg' fun _ ↦ rfl
    · exact fun a h ↦ h.elim (fun h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hok'.2 h))
        (fun h ↦ Or.inr (Or.inl h))
    have hO : Own1 c g2 cc cb sb t0 st2.data :=
      Own1.ofOwn hR (hseg plo _ hplo fun j hj ↦ v j (by omega))
        ((v 128 (by decide)).trans hns)
        (fun j hj h1 h2 h3 h4 ↦ k2 j h1 h2 h3 h4 (own1Keep j hj).2.1 (own1Keep j hj).2.2) hhdr hblk hgrp
    have h130 : g2 130 = c.hs.ptr := by
      rw [v 130 (by decide)]
      exact (run_loads he hmid hhi rfl h13 h14).2.1
    rcases hal.2 with ⟨h0', hlive⟩ | ⟨h0', hH, -, hlive⟩
    · exact ⟨cc, cb, sb, t0, [], hrt _ (Fr.RtNow.same hmid1.rt hmid1.kept.toRel hal.1 hlive hal.2.2)
        hmid1.xbFoot hmid1.xbDisj, hO, h130, Nat.pos_of_ne_zero hns0, .inl ⟨h0', rfl⟩⟩
    · have hrt2 := Fr.RtNow.alloc he.ok hmid1.rt hmid1.kept.toRel hal.1 hH hlive hal.2.2
      refine ⟨cc, cb, sb, t0, [(g2 121, 40 * c.ns)], hrt _ hrt2 ?_ ?_, hO, h130,
        Nat.pos_of_ne_zero hns0, .inr ⟨h0', rfl⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact handed_foot he hhi.le hmid1.rt hmid1.kept hH
        · exact hmid1.xbFoot b hb
      · exact xbDisj_alloc (xb := sb ++ cb) hrt2 (.of_eq hlive)
          (fun b hb ↦ (hmid1.rt.live b).mpr (.inl (List.mem_append_left _ hb))) hmid1.xbDisj
          (by omega)
  -- the walk
  have hlen : cc + 1 < c.bs.length := Nat.lt_of_le_of_lt hhi he.hi
  have μ28 : ∀ g', g' 26 = g 26 → μ c 28 g' st.data < μ c 25 g st.data := fun g' h ↦
    μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) h
  -- the test `n_s = 0`
  have nzE := fun {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 nsS nsS) (.lit 0)).eval E = b) ↦
    (nz_eval (E := E) hns hns64).symm.trans h
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wPostOwn ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ (copy_fits hns hfit hc.1).elim, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨_, hc, _⟩ ↦ (copy_fits hns hfit hc.1).elim, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inr ⟨28, _, toCnt ploNone wPostOwn.S1 st' (plo_val he hmid hhi rfl h12 hc.2.2.1)
      rfl hm hpc hokN0 (of_decide_eq_true (nzE hc.1)), μ28 _ (gOf_keep rfl E 26 (by decide))⟩)
  · exact (toMal ploNone wPostOwn.S2 st1 (plo_val he hmid hhi rfl h12 hc.2.2.1) rfl hm hpc hokM0
      rsp2 rdi2 (of_decide_eq_false (nzE hc.1)) (copy_le hns hns64 hc.2.1)).monoR fun st2 h ↦
        .inr ⟨26, _, h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
          (gC_keep rfl rfl E st2.data 26 (by decide))⟩
  · exact .done _ (.inr ⟨28, _, toCnt ploSome wPostOwn.S4 st' (plo_val he hmid hhi rfl h12 hc.2.2.1)
      rfl hm hpc hokN1 (of_decide_eq_true (nzE hc.1)), μ28 _ (gOf_keep rfl E 26 (by decide))⟩)
  · exact (toMal ploSome wPostOwn.S5 st1 (plo_val he hmid hhi rfl h12 hc.2.2.1) rfl hm hpc hokM1
      rsp5 (rdi5.trans rdi2) (of_decide_eq_false (nzE hc.1)) (copy_le hns hns64 hc.2.1)).monoR fun st2 h ↦
        .inr ⟨26, _, h, μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
          (gC_keep rfl rfl E st2.data 26 (by decide))⟩

end

#guard_axioms postOwn_step

end ProverX64V3Clmul.Execute.SegRun.Worker
