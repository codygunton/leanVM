module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadWalks

/-!
# `merge`'s head in `segments::run` (x86-64): `wHead`, from `cHead` to its leaves

From `MergeHead j` the machine is at the template `cHead` (`2241`, `mergeHead_at2`, from
`at2_head`). Its walk `wHead` has three leaves (`head_step`):

- `4958`, the bounds' panic, when the frame's word `240` (`j`) is the one at `424` (`L`): never,
  as `j < L` (`mergeHead_words`);
- `2317` (`cSteps`), when `nn = 0` (the frame's word `224`): no block for `end.cursors`; the edge
  `wHead_edges` under the ghosts `[(50, .load 14 0 8)]` (`b = bounds[j + 1]`), its frame
  `wHead_cov`;
- the call of `__rust_alloc(8 nn, 8)` returning to `2259` (`cAllocA`), when `0 < nn`.

Both leaves write only the frame's words `limH` (`wHead_within`): memory elsewhere is as at
`cHead`, so output `j`'s address at the frame's word `176` stays (`cSteps`'s alias). `sc_next` is
`At2.next` between two templates of `Serial.sc` with no new region: the bounds (`spill_ok`), the
ghosts (`BaseG.of_gOf`) and the frame (`covered_cov`) are the templates'.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat')

/-! ## Words of the frame -/

public section

variable [Host] {c : Ctx}

/-- The frame's offset `o` is region 0's `o + 8`. -/
theorem frame_add (c : Ctx) (o : Nat) :
    c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- **A load of the frame's word `o`** at a template (region 0 at `R - 8`). -/
theorem frame_load {E : Env} (h0 : E.base 0 = c.R - 8#64) {o v : Nat}
    (h : WordAt E.mem0 (c.R + BitVec.ofNat 64 o) 8 v) : E.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
  eval_load (by rw [h0, frame_add]; exact h)

omit [Host] in
/-- An 8-byte word's value is below `2 ^ 64`. -/
theorem wordAt8_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact (wordOf_lt_pow d a 8).trans_eq (by norm_num)

omit [Host] in
/-- `BitVec.ofNat 64` is injective below `2 ^ 64`. -/
theorem ofNat_inj64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have e := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

end

/-! ## A leaf at a template with no new region -/

public section

variable [Host] {c : Ctx}

/-- **A leaf at a template of `Serial.sc` with no new region** (`B`'s regions all `A`'s, `p` at
least their count): `At2.next` with the bounds `Serial.spillAligned` (`spill_ok`), the ghosts
`BaseG` (`σ` from `45` on) and the frame from `covered`; `B`'s aliases `hal`. -/
theorem sc_next {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {it : BitVec 64} (hL : Layout c) (hg : BaseG c it g)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {B : Cut2} {i : Nat}
    {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {dty : List (Nat × Nat × Nat)}
    (hB : B = Serial.sc i regs words rs al ro born vregs ret labs [] dty) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1) {p : Nat} (hp : B.rs.length ≤ p)
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true)
    (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' c.rel := by
  subst hB
  have hv : GOk σ [] (A.envAt c.k g st.data) (gOf σ (A.envAt c.k g st.data)) := fun _ _ ↦ rfl
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  refine hA.next hm hpc hok (fresh2_none hp) hal (fun q hq ↦ ?_)
    (fun a h ↦ covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) hv hcv (fun _ h ↦ h) a h) hP
  have hq' : q ∈ Serial.spillAligned ++ [] := hq
  rw [List.append_nil] at hq'
  have h0 : ∀ r, r < 13 → ((Serial.sc i regs words rs al ro born vregs ret labs [] dty).envAt c.k
      (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? = (Top.baseRegions c)[r]? :=
    fun r hr ↦ hg'.region_base (i := i) (regs := regs) (words := words) (rs := rs) (al := al)
      (ro := ro) (born := born) (vregs := vregs) (ret := ret) (labs := labs) (bnds := [])
      (dty := dty) hr
  exact spill_ok hg' hL ((h0 0 (by decide)).trans rfl) ((h0 10 (by decide)).trans rfl)
    ((h0 11 (by decide)).trans rfl) q hq'

end

/-! ## `wHead` -/

public section

variable [Host] {c : Ctx}

/-- **The head's facts at its template**: the shared ghosts (`BaseG`), output `j`'s address
(ghost `45`) at the frame's word `176`, `bounds[j + 1]`'s (ghost `46`) from the bounds' at `112`. -/
@[expose] def headP (c : Ctx) (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ (∃ it, BaseG c it g) ∧ WordAt d.dmem (c.R + 176#64) 8 (g 45).toNat ∧
    ∃ bp : BitVec 64, WordAt d.dmem (c.R + 112#64) 8 bp.toNat ∧
      g 46 = bp + BitVec.ofNat 64 (8 * (j + 1))

/-- **From `MergeHead j` to `cHead`** (`at2_head`), with `headP`. -/
theorem mergeHead_at2 [ObPin] {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Layout c)
    (hM : MergeHead c s t yp p n j es' bl own σ tb st) :
    ∃ g, At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st c.rel :=
  at2_head hL hM fun it ob bp _ h176 h112 ↦ by
    have e45 : baseGhosts c it (headOwn st.data.dmem (slot ob j) c.ma
        (bp + BitVec.ofNat 64 (8 * (j + 1)))) 45 = slot ob j := by
      rw [baseGhosts_own (j := 45) (by decide)]
      simp [headOwn]
    have e46 : baseGhosts c it (headOwn st.data.dmem (slot ob j) c.ma
        (bp + BitVec.ofNat 64 (8 * (j + 1)))) 46 = bp + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [baseGhosts_own (j := 46) (by decide)]
      simp [headOwn]
    refine ⟨⟨it, baseG_baseGhosts c it _⟩, ?_, bp, h112, e46⟩
    rw [e45]
    exact h176

/-- **The frame's words `wHead` tests at `MergeHead j`**: `j` at `240`, `L` at `424` with
`j < L`, `nn = min (at2.cursors.len(), dcur.len())` at `224`. -/
theorem mergeHead_words [ObPin] {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState}
    (hM : MergeHead c s t yp p n j es' bl own σ tb st) :
    ∃ L, WordAt st.data.dmem (c.R + 240#64) 8 j ∧ WordAt st.data.dmem (c.R + 424#64) 8 L ∧
      j < L ∧ WordAt st.data.dmem (c.R + 224#64) 8 (min p.at2.cursors.length p.dcur.length) := by
  obtain ⟨_, _, _, _, _, -, hlen, hj, -, -, -, -, -, -, -, -, -, h240, -⟩ := hM.model
  obtain ⟨_, -, -, -, -, h424, -⟩ := hM.bounds
  obtain ⟨-, h224, -⟩ := hM.setup
  exact ⟨_, h240, h424, hlen ▸ hj, h224⟩

/-- **`wHead`'s step** from `cHead` (ghosts `g`, `BaseG`), with `j` at the frame's word `240`, `L`
at `424` (`j < L`), `nn` at `224` and output `j`'s address (ghost `45`) at `176`: the bounds'
panic (`4958`) is not reached; with `nn = 0` the machine is at `cSteps` (`k1`) with facts `P1`
(`hP1`, from the leaf's state, memory outside `limH` as at `cHead`); with `0 < nn` it calls
`__rust_alloc` (`k2`, the call's leaf, memory outside `limH` as at `cHead`). -/
theorem head_step (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead P g st c.rel) {j L nn : Nat}
    (h240 : WordAt st.data.dmem (c.R + 240#64) 8 j)
    (h424 : WordAt st.data.dmem (c.R + 424#64) 8 L) (hjL : j < L)
    (h224 : WordAt st.data.dmem (c.R + 224#64) 8 nn)
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat)
    {P1 : (Nat → BitVec 64) → MachineData → Prop} {R : MachineState → Prop}
    (hP1 : ∀ st' : MachineState, nn = 0 → Match (cHead.envAt c.k g st.data) wHead.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cHead.envAt c.k g st.data) limH) →
      P1 (gOf [(50, .load 14 0 8)] (cHead.envAt c.k g st.data)) st'.data)
    (k1 : ∀ st' : MachineState, At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P1
      (gOf [(50, .load 14 0 8)] (cHead.envAt c.k g st.data)) st' c.rel →
      Eventually (step1 Host.exe) R st')
    (k2 : ∀ st1 : MachineState, 0 < nn → Match (cHead.envAt c.k g st.data) wHead.S2 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InLim (cHead.envAt c.k g st.data) limH) →
      Stop.Ok (cHead.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2259) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  set E := cHead.envAt c.k g st.data
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have l248 : E.load 0 248 8 = BitVec.ofNat 64 j := frame_load hb0 h240
  have l432 : E.load 0 432 8 = BitVec.ofNat 64 L := frame_load hb0 h424
  have l232 : E.load 0 232 8 = BitVec.ofNat 64 nn := frame_load hb0 h224
  have hLlt : L < 2 ^ 64 := wordAt8_lt h424
  have hnlt : nn < 2 ^ 64 := wordAt8_lt h224
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have hreg0 : (cHead.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRH]; rfl
  have havoid : avoid cHead.toCut 0 184 192 limH = true := by decide
  refine At2.walkB hp hA wHead ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4958`: `j = L`, never
    have hc1 : (SBool.cmp .eq .W64 (.load 0 248 8) (.load 0 432 8)).eval E = true := hc.1
    have e : BitVec.ofNat 64 j = BitVec.ofNat 64 L := by
      simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, l248, l432, beq_iff_eq] using hc1
    exact absurd (ofNat_inj64 (hjL.trans hLlt) hLlt e) (Nat.ne_of_lt hjL)
  · -- `2317` (`cSteps`): `nn = 0`
    have hc1 : (SBool.cmp .eq .W64 (.load 0 232 8) (.lit 0)).eval E = true := hc.1
    have h0 : nn = 0 := ofNat_inj64 hnlt (Nat.two_pow_pos 64) (by
      simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, l232, beq_iff_eq] using hc1)
    have hm : Match E wHead.S1 st'.data := hm
    have hso : SameOutside st.data.dmem st'.data.dmem (InLim E limH) :=
      hm.sameOutside_within hA.wf wHead_within.1
    set g' := gOf [(50, .load 14 0 8)] E
    have hg' : BaseG c it g' := hg.of_gOf (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      decide) fun _ ↦ rfl
    have hR : cSteps.regions g' = Top.baseRegions c ++ [(g 45, 584)] :=
      hg'.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
    have hb0' : (cSteps.envAt c.k g' st'.data).base 0 = c.R - 8#64 :=
      Env.base_eq (n := 2456) (show (cSteps.regions g')[0]? = _ by rw [hR]; rfl)
    have hb13 : (cSteps.envAt c.k g' st'.data).base 13 = g 45 :=
      Env.base_eq (n := 584) (show (cSteps.regions g')[13]? = _ by rw [hR]; rfl)
    -- output `j`'s address at the frame's word `176`, which the leaf does not write
    have h176' : WordAt st'.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
      h176.of_agree fun i hi ↦ hso _ (by
        rw [show c.R + 176#64 + BitVec.ofNat 64 i = c.R - 8#64 + BitVec.ofNat 64 (176 + i + 8) by
          rw [frame_add, BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact not_inLim hA.wf hreg0 (by decide) havoid (by omega) (by omega))
    refine k1 st' (sc_next (B := cSteps) (σ := [(50, .load 14 0 8)]) (p := 14) hL hg hA rfl hm hpc
      (fun q hq ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        decide) (by decide) wHead_edges.1 wHead_cov ?_ (hP1 st' h0 hm hso))
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    show (cSteps.envAt c.k g' st'.data).load 0 (176 + 8) 8 =
      (cSteps.envAt c.k g' st'.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0' h176', hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · -- the call of `__rust_alloc(8 nn, 8)`: `0 < nn`
    have hc1 : (SBool.cmp .eq .W64 (.load 0 232 8) (.lit 0)).eval E = false := hc.1
    have hne : BitVec.ofNat 64 nn ≠ BitVec.ofNat 64 0 := by
      simpa only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, l232, beq_eq_false_iff_ne] using hc1
    exact k2 st1 (Nat.pos_of_ne_zero fun h ↦ hne (by rw [h])) hm
      (hm.sameOutside_within hA.wf wHead_within.2) hpc

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
