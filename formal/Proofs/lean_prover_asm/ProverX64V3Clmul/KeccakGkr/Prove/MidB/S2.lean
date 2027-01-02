module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopFree
public import ProverX64V3Clmul.KeccakGkr.Prove.TailTCall
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLayerPre
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim
public import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Witness::prove` from `eq_table(&segment)`'s return to `eq`'s drop (x86-64)

`s2_step` (`S2Stmt`): from `c1664` (`P1664`) the bound check of `segments - 1` against `eq`'s
length (`w1664`, a stop past it), the product `eq_table(&segment)[segments - 1] · output.value`
added to `cv` into the first claim's value (`w1669`, `ValStmt`), and `eq`'s buffer freed
(`w1724`), to `c1727` (`P1727`).

- `P1664.transport`, `PEnd.step`: the states across stretches that keep the ghosts they read and
  the bytes `KeepS`;
- `s2_head`: from `c1664` to `c1669` (`P1669`), or a stop: the entry (region `8`, a piece of
  `eq`'s buffer, born) and the reduction table (region `9`, read bytes) fresh, then
  `At2.withRed`;
- `s2_val`: from `c1669` to `c1724` (`P1724`), the value `w1669` stores `claim0M`'s, by
  `ValStmt`;
- `s2_free`: from `c1724` to `c1727`, `free` of `eq`'s buffer (its capacity is not `0`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At at')

/-! ## The state before the product -/

@[expose] public section

variable [Kraken.Labels]

/-- **Before the product** (`c1669`): `P1664`, `segments - 1` below `eq`'s length, the entry's
address (ghost `94`) `24 (segments - 1)` bytes into `eq`'s buffer. -/
structure P1669 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P1664 c pl g d
  idx : (g 67).toNat < (eqSegM c).size
  g94 : g 94 = g 91 + BitVec.ofNat 64 (24 * (g 67).toNat)

/-- **The first claim valued** (`c1724`): `eq_table(&segment)`'s block still in front of the run,
the first claim's value at code `1536` (`Val`). -/
structure P1724 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl eqSegBl g d
  val : Val c g

end

/-! ## The states across a stretch -/

public section

variable [Kraken.Labels] {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Kraken.Labels] in
/-- The drops' blocks read only the ghosts below `90`. -/
theorem bl2058_congr {g g' : Nat → BitVec 64} (hg : ∀ j < 90, g' j = g j) :
    bl2058 g' = bl2058 g := by
  simp only [bl2058, bl2063, bl2066, hg 35 (by norm_num), hg 36 (by norm_num),
    hg 38 (by norm_num), hg 39 (by norm_num), hg 43 (by norm_num)]

/-- **The run from `1658` on across a stretch** that keeps the run (`RunT.same`), the moved
arguments' bytes and the ghosts below `90`. -/
theorem MidRunT.transport {bl : List Region} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : MidRunT c pl bl g d) (hg : ∀ j < 90, g' j = g j) (hk : Kept d.dmem d'.dmem)
    (hag : ∀ p, d'.dmem.get? p = d.dmem.get? p) : MidRunT c pl bl g' d' := by
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := h
  rw [← bl2058_congr hg] at hrun hpos hdisj
  exact ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun.same hk hag, hpos, hdisj,
    movedAt_held (F := fun _ ↦ True) (bl := a.taken) hmv (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
      (fun _ h ↦ h) fun p _ ↦ hag p, hwh⟩

omit [Kraken.Labels] in
/-- `24 · n` bytes from `ptr`'s address hold `n` elements of a slice there. -/
theorem slice_agree {d d' : DataMem} {ptr : BitVec 64} {xs : List LeanVM.Parameters.E}
    (h : SliceAt 24 8 (F192At (fun _ ↦ True)) d ptr.toNat xs)
    (hag : ∀ p, InRange ptr (24 * xs.length) p → d'.get? p = d.get? p) :
    SliceAt 24 8 (F192At (fun _ ↦ True)) d' ptr.toNat xs :=
  sliceE_agree h fun i hi ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hag _ (inRange_of_lt _ hi)

/-- The bytes `PEnd` and `MidRunT` read besides the run: `mu` (frame bytes `1576` on), `eq` and the
`AtInstance` before `open` moves them (`512`, `360`), `open`'s moved blocks and the drops'. -/
def KeepS (c : Call) (a : OpenMoved) (g : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  InRange (fa c 1576) 384 p ∨ InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p ∨
    InRegions (a.taken ++ bl2058 g) p

/-- **`PEnd` across a stretch** that keeps the ghosts below `90` and the direction flag clear:
`open`'s moved arguments `a` (`hold`, at `d`), the bytes `KeepS` kept, the run after it with the
blocks `bl' g'` in front. -/
theorem PEnd.step (he : Entry c) {bl bl' : (Nat → BitVec 64) → List Region}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PEnd c pl bl g d) (hdf : d'.df = false)
    (hg : ∀ j < 90, g' j = g j) {a : OpenMoved} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr}
    {σc' : RtState} {sp : Sponge} {pf : List UInt8}
    (hold : a.eq = eqM c ∧ a.ai = atM c ∧ MovedAt c a 512 360 d.dmem ∧
      Whole c pl a 0 (claim0M c) sp pf)
    (hk : ∀ p, KeepS c a g p → d'.dmem.get? p = d.dmem.get? p)
    (hr' : RunT c lines (bl' g' ++ (a.taken ++ bl2058 g)) sp pf pv σc' d')
    (hpos' : ∀ b ∈ bl' g' ++ (a.taken ++ bl2058 g), 0 < b.2)
    (hdisj' : (bl' g' ++ (a.taken ++ bl2058 g)).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2)) :
    PEnd c pl bl' g' d' := by
  obtain ⟨-, h30, h31, h37, -, hpt, hptL, hcl, hwL, hmu⟩ := h
  obtain ⟨haeq, haai, hmv, hwh⟩ := hold
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  have hseg : (segment c).length ≤ 5 := by rw [length_sampledN]; exact segN_le5 he
  have hL0 : 0 < ptLen c := by unfold ptLen; omega
  have hL64 : ptLen c < 2 ^ 64 := by unfold ptLen; omega
  have h39 : g 39 ≠ 0 := by
    rw [hptL.2]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64] at this
    simp at this
    omega
  have hbl : ∀ b, b = (g 38, 24 * ptLen c) ∨ b = (g 43, 38400) → b ∈ a.taken ++ bl2058 g := by
    rintro b (rfl | rfl) <;> refine List.mem_append_right _ ?_
    · rw [bl2058, vecBl_ne h39, hptL.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
      exact List.mem_cons_self
    · simp [bl2058, bl2063]
  have hrun' : MidRunT c pl (bl' g') g' d' := by
    unfold MidRunT
    rw [bl2058_congr hg]
    exact ⟨a, lines, pv, σc', sp, pf, haeq, haai, hr', hpos', hdisj',
      movedAt_held (F := fun p ↦ InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p)
        (bl := a.taken ++ bl2058 g) hmv (fun _ h ↦ .inl h) (fun _ h ↦ .inr h)
        (fun _ hb ↦ List.mem_append_left _ hb) (fun p hp ↦ hk p (by
          rcases hp with (h | h) | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h)))), hwh⟩
  refine ⟨hdf, hg 30 (by norm_num) ▸ h30, hg 31 (by norm_num) ▸ h31, hg 37 (by norm_num) ▸ h37,
    hrun', ?_, ?_, ?_, hwL, ?_⟩
  · rw [hg 38 (by norm_num)]
    exact slice_agree hpt fun p hp ↦
      hk p (.inr (.inr (.inr ⟨_, hbl _ (.inl rfl), by rwa [← hptL.1]⟩)))
  · rw [hg 39 (by norm_num)]; exact hptL
  · rw [hg 43 (by norm_num)]
    exact slice_agree hcl fun p hp ↦
      hk p (.inr (.inr (.inr ⟨_, hbl _ (.inr rfl), by rwa [hwL] at hp⟩)))
  · have hmuL : (firstM c).mu.length = 16 := muM_length he
    have hfr : (BitVec.ofNat 64 (fr c 1560)) = fa c 1576 := by
      rw [fr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine sliceE_agree hmu fun i hi ↦ ?_
    rw [hfr]
    exact hk _ (.inl (inRange_of_lt _ (by omega)))

/-- **`P1664` across a stretch** that changes no byte and keeps the ghosts below `93`. -/
theorem P1664.transport {g g' : Nat → BitVec 64} {d d' : MachineData} (h : P1664 c pl g d)
    (hg : ∀ j < 93, g' j = g j) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem)
    (hag : ∀ p, d'.dmem.get? p = d.dmem.get? p) : P1664 c pl g' d' := by
  obtain ⟨hpb, hseg, hlen, hne, h67, hcv, hval⟩ := h
  have hg90 : ∀ j < 90, g' j = g j := fun j hj ↦ hg j (by omega)
  have hbl : eqSegBl g' = eqSegBl g := by
    simp only [eqSegBl, hg 90 (by norm_num), hg 91 (by norm_num)]
  obtain ⟨hdf0, h30, h31, h37, hrun, hpt, hptL, hcl, hwL, hmu⟩ := hpb
  refine ⟨⟨hdf.trans hdf0, hg 30 (by norm_num) ▸ h30, hg 31 (by norm_num) ▸ h31,
      hg 37 (by norm_num) ▸ h37,
      hbl ▸ hrun.transport hg90 hk hag, ?_, ?_, ?_, hwL,
      sliceE_agree hmu fun i _ ↦ hag _⟩, ?_, ?_, ?_, ?_, ?_, hval⟩
  · rw [hg 38 (by norm_num)]; exact sliceE_agree hpt fun i _ ↦ hag _
  · rw [hg 39 (by norm_num)]; exact hptL
  · rw [hg 43 (by norm_num)]; exact sliceE_agree hcl fun i _ ↦ hag _
  · rw [hg 91 (by norm_num)]; exact sliceE_agree hseg fun i _ ↦ hag _
  · rw [hg 90 (by norm_num), hg 92 (by norm_num)]; exact hlen
  · rw [hg 91 (by norm_num)]; exact hne
  · rw [hg 67 (by norm_num)]; exact h67
  · rw [hg 64 (by norm_num), hg 65 (by norm_num), hg 66 (by norm_num)]; exact hcv

end

/-! ## The read bytes at a cut -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **No read byte is dirty** at a cut whose dirty ranges are the frame's and the transcript's
(`base`'s), regions `0` and `3` the entry's. -/
theorem dirty_notRdE (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    (h3 : env.regions[3]? = some (reg c.m0 .rdx, 288)) {a : BitVec 64}
    (ha : InLim env [(0, 0, 2008), (3, 0, 288)] a) : ¬c.Rd a := by
  obtain ⟨h1, h2, h3', h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  intro hrd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp only at hlo hhi
  · rw [h0] at hb
    cases hb
    exact (he.rd a hrd).2.1 (he.stack_of_frame (by rw [inRange_iff (by omega)]; omega))
  · rw [h3] at hb
    cases hb
    have hnw := he.apart3.2.1
    unfold NoWrap at hnw
    exact (he.rd a hrd).2.2.2.1 (by rw [inRange_iff hnw]; exact ⟨hlo, hhi⟩)

/-- **A read byte keeps its entry value** at a cut over `OutT` whose dirty bytes are none. -/
theorem rd_keep (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c)))
    (hd : ∀ a, InLim (A.envAt k g st.data) A.dirty a → ¬c.Rd a) {p : BitVec 64} (hp : c.Rd p)
    (hm : (c.m0.dmem.get? p).isSome) : st.data.dmem.get? p = c.m0.dmem.get? p :=
  hA.frame p fun h ↦ by
    rcases h with h | h | h | h
    · exact hd p h hp
    · exact h
    · exact rd_notOutT he hp h
    · exact not_unm_of_isSome hm h

end

/-! ## From `c1664` to `c1669` -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Host] in
theorem dropCut_c1664 : DropCut c1664 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

omit [Host] in
/-- `3 x · 8`, as the code forms `x`'s offset, is `24 x` for `x` below `32`. -/
theorem times3x8 {x : BitVec 64} (hx : x.toNat < 32) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64)) 8#64 =
      BitVec.ofNat 64 (24 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have h2 : x.toNat * 2 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : x.toNat * 2 < 64) (by norm_num)
  have h3 : x.toNat + x.toNat * 2 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega : x.toNat + x.toNat * 2 < 96) (by norm_num)
  have h24 : (x.toNat + x.toNat * 2) * 8 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega : (x.toNat + x.toNat * 2) * 8 < 768) (by norm_num)
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by norm_num),
    Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by norm_num), Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h24,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 24 * x.toNat < 768) (by norm_num))]
  omega

omit [Host] in
/-- `c1669e`'s regions below `8` are `c1664`'s, its ghosts there kept. -/
theorem c1669e_regions_lt {g g' : Nat → BitVec 64} (hg : ∀ j < 93, g' j = g j) {r : Nat}
    (hr : r < 8) : (c1669e.regions g')[r]? = (c1664.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show some (g' _, _) = some (g _, _)
    rw [hg _ (by decide)]

/-- `segments - 1` is below the segment's `eq` table's length, `2 ^ ⌈log₂ segments⌉`. -/
theorem segments_lt_eqSeg (he : Entry c) : (shM c).segments - 1 < (eqSegM c).size := by
  rw [eqSegM, ProverAsm.Mle.eqTable_size, length_sampledN]
  have hd0 := he.shape.depth_pos
  have hdvd := he.shape.depth_dvd
  have hd24 : c.w.shape.depth ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  unfold segN shM ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
  simp only
  generalize c.w.shape.depth = d at hd0 hd24 hdvd
  interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide

/-- **The bound check and the operands** (`w1664`): from `c1664`, `c1669` with the entry (region
`8`) and the reduction table (region `9`); the bound check's stop (`segments - 1` past `eq`'s
length) is dead (`segments_lt_eqSeg`). -/
theorem s2_head (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c1664 (P1664 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1669 (P1669 c pl) g' st' (rtRel (RelC c))) st := by
  obtain ⟨-, -, hrax⟩ := w1664_ok
  -- The bound holds: `segments - 1` below `eq`'s length.
  have hult : BitVec.ult ((c1664.envAt k g st.data).vars 67) ((c1664.envAt k g st.data).vars 92) =
      true := by
    have hsz32 : (eqSegM c).size ≤ 32 := by
      rw [eqSegM, ProverAsm.Mle.eqTable_size, length_sampledN]
      exact (Nat.pow_le_pow_right (by norm_num) (segN_le5 he)).trans (by norm_num)
    show BitVec.ult (g 67) (g 92) = true
    rw [BitVec.ult_iff_lt, BitVec.lt_def, hA.p.g67, hA.p.eqLen.1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact segments_lt_eqSeg he
  refine At2.walk hp hA w1664 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64] at h
      rw [hult] at h
      exact absurd h (by decide),
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c1664.envAt k g st.data
  have hP := hA.p
  obtain ⟨hpb, hseg, hlen, hne, h67, hcv, hval⟩ := hP
  obtain ⟨a, lines, pv, σc, sp, pf, -, -, hrun, hpos, hdisj, -, -⟩ := hpb.run
  have hb0 := drop_region0 (k := k) dropCut_c1664 hA.fixed.base_eq st.data
  have hregA : (c1664.envAt k g st.data).regions = entryC.regions (gE c) :=
    regions_onEntry (at2_ofT hA rfl) ⟨rfl, rfl⟩
  have hk1 := hm.kept_ro hA.wf
  have hk01 := hA.kept.trans hk1
  have hag : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf w1664_ww p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  -- The bound: `segments - 1` below `eq`'s length, `2 ^ L` with `L ≤ 5`.
  have hlt : (g 67).toNat < (g 92).toNat := by
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_false'] at h
    exact BitVec.ult_iff_lt.mp h
  have hsz : (eqSegM c).size = 2 ^ (segment c).length := ProverAsm.Mle.eqTable_size _
  have hseg5 : (segment c).length ≤ 5 := by rw [length_sampledN]; exact segN_le5 he
  have hsz32 : (eqSegM c).size ≤ 32 := by
    rw [hsz]; exact (Nat.pow_le_pow_right (by norm_num) hseg5).trans (by norm_num)
  have h92 : (g 92).toNat = (eqSegM c).size := by
    rw [hlen.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hidx : (g 67).toNat < (eqSegM c).size := h92 ▸ hlt
  -- The ghosts after the edge.
  set g' := gOf (σ1669 w1664.S1) env with hg'
  have hgk : ∀ j < 93, g' j = g j := fun j hj ↦ gOf_keep fun q hq ↦ by
    simp only [σ1669, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only <;> omega
  have h95 : g' 95 = BinOp.apply .add .W64 (g 67) (BinOp.apply .mul .W64 (g 67) 2#64) := by
    show (regOf w1664.S1 .rax).eval env = _
    rw [hrax]; rfl
  have h94 : g' 94 = g 91 + BitVec.ofNat 64 (24 * (g 67).toNat) := by
    show (mkAdd64 (.var 91) (mkBin .mul .W64 (regOf w1664.S1 .rax) (.lit 8))).eval env = _
    rw [eval_mkAdd64, eval_mkBin, ← times3x8 (by omega), hrax]
    rfl
  have h93 : g' 93 = addrOf redLabel := rfl
  -- The entry's bytes: `eq`'s buffer's, a block of the run.
  have hblk := hrun.blocks _ List.mem_cons_self
  have hla := hrun.frame.2.2.1
  have hnw : NoWrap (g 91) (24 * (g 90).toNat) := (hla.2.2 _ hblk.1).2.1
  have h90 : (g 90).toNat = (eqSegM c).size := hlen.2
  have hin8 : ∀ i < 24, InRange (g 91) (24 * (g 90).toNat) (g' 94 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [h94, add_add_ofNat]
      exact inRange_of_lt _ (by rw [h90]; omega)
  have hR8 : (c1669e.regions g')[8]? = some (g' 94, 24) := rfl
  have hR9 : (c1669e.regions g')[9]? = some (g' 93, 16) := rfl
  have hRlt : ∀ r < 8, (c1669e.regions g')[r]? = (entryC.regions (gE c))[r]? := fun r hr ↦ by
    rw [c1669e_regions_lt hgk hr, ← hregA]; rfl
  have hRbig : ∀ r, 10 ≤ r → (c1669e.regions g')[r]? = none := fun r hr ↦ by
    rw [Cut.regions_get, List.getElem?_eq_none (by
      show r ≥ (rs0 ++ [(94, 24), (93, 16)]).length
      simp [rs0_eq]; omega)]
    rfl
  -- Entry regions `0`, `1`, `3`: the frame, the opening, the transcript.
  have hent : ∀ r2 b2 n2, r2 < 8 → (c1669e.regions g')[r2]? = some (b2, n2) →
      r2 ∉ c1669e.ro → (b2, n2) = (c.base, 2016) ∨ (b2, n2) = (reg c.m0 .rdi, 48) ∨
        (b2, n2) = (reg c.m0 .rdx, 288) := fun r2 b2 n2 hr hb hro ↦ by
    rw [hRlt r2 hr, entry_regions] at hb
    rcases (show r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 ∨ r2 = 7 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact absurd (by decide) hro
    · exact .inr (.inr rfl)
    all_goals exact absurd (by decide) hro
  have hfr : Fresh2 c.m0 st1.data (OutT c) c1669e g' 8 := by
    intro r hr b n hb
    rcases (show r = 8 ∨ r = 9 ∨ 10 ≤ r by omega) with rfl | rfl | h10
    · rw [hR8] at hb
      cases hb
      refine ⟨fun i hi ↦ ?_, ?_, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun h ↦ absurd (by decide) h,
        fun _ i hi ↦ ?_⟩
      · rw [hag]; exact live_mapped hla hblk.1 (hin8 i hi)
      · unfold NoWrap at hnw ⊢
        rw [h90] at hnw
        rw [h94, toNat_add_ofNat _ _ (by omega)]
        omega
      · have hro' : r2 ∉ c1669e.ro := hro.resolve_left (by decide)
        rcases (show r2 < 8 ∨ r2 = 9 ∨ 10 ≤ r2 by omega) with h8 | rfl | h10
        · have hn2 : ∀ x, (b2, n2) = x → 0 < x.2 → 0 < n2 := fun x hx h ↦ by rw [← hx] at h; exact h
          refine apart_of_class (P := Prov c) (r := (g' 94, 24)) (s := (b2, n2)) (by norm_num)
            ?_ (fun p hp ↦ ?_) fun p hp hpv ↦ ?_
          · rcases hent r2 b2 n2 h8 hb2 hro' with h | h | h <;> exact hn2 _ h (by norm_num)
          · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
            exact hblk.2 _ (hin8 i hi)
          · rcases hent r2 b2 n2 h8 hb2 hro' with h | h | h <;>
              simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
            · exact he.prov_off hpv (he.stack_of_frame hp)
            · exact he.opening_not_prov hp hpv
            · exact he.ps_not_prov hp hpv
        · exact absurd (by decide) hro'
        · rw [hRbig r2 h10] at hb2; cases hb2
      · rcases prov_outT (hblk.2 _ (hin8 i hi)) with h | h
        · exact .inl h
        · exact .inr (Option.isNone_iff_eq_none.mp h)
    · rw [hR9] at hb
      cases hb
      refine ⟨fun i hi ↦ ?_, he.t220.1.2.1, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ i hi ↦ rd_notOutT he (red_rd he hi).1, fun h ↦ absurd h (by decide)⟩
      · exact hk01.getRt (he.rd_not_rel (red_rd he hi).1) (red_rd he hi).2
      · have hro' : r2 ∉ c1669e.ro := hro.resolve_left (by decide)
        rcases (show r2 < 8 ∨ r2 = 8 ∨ 10 ≤ r2 by omega) with h8 | rfl | h10
        · have hn2 : ∀ x, (b2, n2) = x → 0 < x.2 → 0 < n2 := fun x hx h ↦ by rw [← hx] at h; exact h
          refine apart_of_class (P := c.Rd) (r := (addrOf redLabel, 16)) (s := (b2, n2))
            (by norm_num) ?_ (fun p hp ↦ ?_) fun p hp hrd ↦ ?_
          · rcases hent r2 b2 n2 h8 hb2 hro' with h | h | h <;> exact hn2 _ h (by norm_num)
          · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
            exact (red_rd he hi).1
          · rcases hent r2 b2 n2 h8 hb2 hro' with h | h | h <;>
              simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
            · exact (he.rd p hrd).2.1 (he.stack_of_frame hp)
            · exact (he.rd p hrd).2.2.1 hp
            · exact (he.rd p hrd).2.2.2.1 hp
        · exact absurd (by decide) hro'
        · rw [hRbig r2 h10] at hb2; cases hb2
    · rw [hRbig r h10] at hb; cases hb
  -- The environment at `c1669e`.
  let env' := c1669e.envAt k g' st1.data
  have hb0' : env'.regions[0]? = some (c.base, 2016) := by
    show (c1669e.regions g')[0]? = _
    rw [hRlt 0 (by norm_num), ← hregA]; exact hb0
  have hb3' : env'.regions[3]? = some (reg c.m0 .rdx, 288) := by
    show (c1669e.regions g')[3]? = _
    rw [hRlt 3 (by norm_num), entry_regions]; rfl
  have hb8' : env'.base 8 = g' 94 := Env.base_eq (env := env') hR8
  have hb9' : env'.base 9 = addrOf redLabel := (Env.base_eq (env := env') hR9).trans h93
  have hal : ∀ q ∈ c1669e.aliases, q.1.eval env' = env'.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [show c1669e.aliases = [(eqElemS, 8, 0)] from rfl, List.mem_singleton] at hq
    subst hq
    show (mkAdd64 (.var 91) (mkBin .mul .W64 (.var 95) (.lit 8))).eval env' = _
    rw [eval_mkAdd64, eval_mkBin, hb8', h94, BitVec.ofInt_ofNat, BitVec.add_zero]
    show g' 91 + BinOp.apply .mul .W64 (g' 95) 8#64 = _
    rw [h95, times3x8 (by omega), hgk 91 (by norm_num)]
  have hP1 : P1669 c pl g' st1.data :=
    ⟨P1664.transport ⟨hpb, hseg, hlen, hne, h67, hcv, hval⟩ hgk hm.df hk1 hag,
      by rw [hgk 67 (by norm_num)]; exact hidx,
      by rw [h94, hgk 91 (by norm_num), hgk 67 (by norm_num)]⟩
  have hA1 : At2 k c.m0 2008 (OutT c) NoH c1669e (P1669 c pl) g' st1 (rtRel (RelC c)) := by
    refine At2.nextF (B := c1669e) (H' := NoH) hA hm hpc e1669 hfr hal (fun q hq ↦ ?_)
      (covered_cov (fun _ _ ↦ rfl) e1669_cov fun a h ↦ h) hP1
    simp only [show c1669e.bounds = [alignFact 0 16, alignFact 9 16] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align0 he hb0'
    · show (BinOp.apply .and .W64 ((Sym.ptr 9 ((0 : Nat) : Int)).eval env')
        (BitVec.ofNat 64 15)).toNat < 1
      have hR9' : env'.regions[9]? = some (addrOf redLabel, 16) := by rw [← h93]; exact hR9
      rw [eval_ptr hR9' 0, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := he.t220.2
      omega
  exact .done _ (⟨g', At2.withRed he hA1 hb9' (fun a ha ↦ dirty_notRdE he hb0' hb3' ha) hal⟩)

end

/-! ## The product: from `c1669` to `c1724` -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- A limb's word loaded from region `r` at `off`, where it lies: the limb. -/
theorem load_limb {R : BitVec 64 → Prop} {env : Env} {r off : Nat} {a : BitVec 64}
    {x : LeanVM.Parameters.K} (hb : env.base r + BitVec.ofNat 64 off = a)
    (h : ProverAsm.Statement.KAt R env.mem0 a x) :
    ((Sym.load r off 8).eval env).toNat = x.lane.toNat := by
  rw [load_of_wordAt hb (wordAt_of_natAt h), BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_eq h.1 (by norm_num))

/-- A number in read bytes at the entry is there at a cut whose dirty bytes are none. -/
theorem natAt_keep (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c)))
    (hd : ∀ a, InLim (A.envAt k g st.data) A.dirty a → ¬c.Rd a) {a : BitVec 64} {n v : Nat}
    (hv : ProverAsm.Statement.NatAt c.Rd c.m0.dmem a n v) :
    ProverAsm.Statement.NatAt c.Rd st.data.dmem a n v := by
  refine natAt_agree hv fun i hi ↦ rd_keep he hA hd ?_ ?_
  · exact hv.2.2 i (by simpa [ProverAsm.Statement.leBytes] using hi)
  · have := hv.2.1 i (by simpa [ProverAsm.Statement.leBytes] using hi)
    rw [this]; rfl

/-- **The product** (`w1669`): from `c1669`, the first claim's value `cv + eq[segments - 1] ·
output.value` stored at code `1536` (`ValStmt`), at `c1724`. -/
theorem s2_val (hp : Placed WitnessProve.code k) (he : Entry c) (hvs : ValStmt)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1669 (P1669 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1724 (P1724 c pl) g' st' (rtRel (RelC c))) st := by
  refine At2.walk hp hA w1669 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c1669.envAt k g st.data
  obtain ⟨⟨hpb, hseg, hlen, hne, h67, hcv, hval⟩, hidx, h94⟩ := hA.p
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := hpb.run
  have hBc : DropCut c1724 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  have hb0 : env.regions[0]? = some (c.base, 2016) := by
    show (c1669.regions g)[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  have hb3 : env.regions[3]? = some (reg c.m0 .rdx, 288) := by
    show (c1669.regions g)[3]? = _
    rw [Cut.regions_get]
    show some (g 3, 288) = _
    rw [show g 3 = _ from hA.fixed.regs .rdx]
  have hb4 : env.base 4 = reg c.m0 .r9 := by
    rw [Env.base_eq (env := env) (b := g 9) (n := 96) (by
      show (c1669.regions g)[4]? = _
      rw [Cut.regions_get]; rfl)]
    exact hA.fixed.regs .r9
  have hb8 : env.base 8 = g 94 := Env.base_eq (env := env) (n := 24) (by
    show (c1669.regions g)[8]? = _
    rw [Cut.regions_get]; rfl)
  have hk1 := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf w1669_ww
  have hlimW : ∀ q ∈ ([(0, 1552, 1576)] : List (Nat × Nat × Nat)), q.1 = 0 ∧ q.2.2 ≤ 2016 := by
    decide
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0 hlimW hp
  -- What the walk keeps: the bytes `KeepS`.
  have hkS : ∀ p, KeepS c a g p → st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp
    refine hs1 p fun hl ↦ ?_
    rcases hp with hp | hp | hp | ⟨b, hb, hin⟩
    · exact inLim_off he hb0 (o := 1576) (n := 384) (by norm_num) (by decide) hp hl
    · exact inLim_off he hb0 (o := 512) (n := 24) (by norm_num) (by decide) hp hl
    · exact inLim_off he hb0 (o := 360) (n := 72) (by norm_num) (by decide) hp hl
    · exact he.prov_off ((hrun.blocks b (List.mem_append_right _ hb)).2 p hin)
        (inLim_stack he hb0 hlimW hl)
  -- The ghosts after the edge.
  set g' := gOf (σ1727 w1669.S0) env with hg'
  have hgk : ∀ j < 96, g' j = g j := fun j hj ↦ gOf_keep fun q hq ↦ by
    simp only [σ1727, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only <;> omega
  -- The operands: `eq[segments - 1]` in region `8`, `output.value` in region `4`.
  have hd : ∀ a, InLim env c1669.dirty a → ¬c.Rd a := fun a ha ↦ dirty_notRdE he hb0 hb3 ha
  set i := (g 67).toNat with hi
  have hil : i < (eqSegM c).toList.length := by rw [Array.length_toList]; exact hidx
  set e := (eqSegM c).toList[i] with he'
  have hE := hseg.2.2.2 i hil
  have hea : env.base 8 = BitVec.ofNat 64 ((g 91).toNat + 24 * i) := by
    rw [hb8, h94, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv := hval
  obtain ⟨v0, v1, v2⟩ := hval
  have hV := hvs env e c.output.value (cvM c)
    (load_limb (by rw [hea, BitVec.add_zero]) hE.1)
    (load_limb (by rw [hea]) hE.2.1) (load_limb (by rw [hea]) hE.2.2)
    (load_limb (by rw [hb4]) (natAt_keep he hA hd v0))
    (load_limb (by rw [hb4, ProverAsm.Statement.at', add_add_ofNat]) (natAt_keep he hA hd v1))
    (load_limb (by rw [hb4, ProverAsm.Statement.at', add_add_ofNat]) (natAt_keep he hA hd v2))
    hcv.1 hcv.2.1 hcv.2.2 w1669.S0 (List.mem_singleton_self _)
  have hval' : (claim0M c).value = cvM c + e * c.output.value := by
    show cvM c + (LeanVM.Prover.eqTable (segment c)).getD ((shM c).segments - 1) 0 *
      c.output.value = _
    rw [← h67, he']
    congr 2
    show (eqSegM c).getD i 0 = _
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true hidx), Array.getElem_toList]
    rfl
  have hVal : Val c g' := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hval']
    · exact hV.1
    · exact hV.2.1
    · exact hV.2.2
  have hP : P1724 c pl g' st1.data := by
    have hbl : eqSegBl g' = eqSegBl g := by
      simp only [eqSegBl, hgk 90 (by norm_num), hgk 91 (by norm_num)]
    rw [← hbl] at hrun1 hpos hdisj
    exact ⟨PEnd.step he hpb (hm.df.trans hpb.df) (fun j hj ↦ hgk j (by omega))
      ⟨haeq, haai, hmv, hwh⟩ hkS hrun1 hpos hdisj, hVal⟩
  refine .done _ ⟨g', At2.nextF (B := c1724) (H' := NoH) hA hm hpc e1724
    (fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _))
    (fun q hq ↦ by rw [hBc.aliases] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) e1724_cov fun a h ↦ h) hP⟩
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc ((hgk 17 (by norm_num)).trans hA.fixed.base_eq) st1.data)

end

/-! ## `eq`'s drop: from `c1724` to `c1727` -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **`eq`'s drop** (`w1724`): its capacity is not `0` (its block is of positive size), so `free`
of its buffer, to `c1727` with the run's blocks those of `1658`. -/
theorem s2_free (hp : Placed WitnessProve.code k) (he : Entry c) (hfree : FreeSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1724 (P1724 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1727 (P1727 c pl) g' st' (rtRel (RelC c))) st := by
  have hAc : DropCut c1724 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  have hBc : DropCut c1727 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨-, r1, rdi, -, hww⟩ := w1724_ok
  obtain ⟨hpb, hVal⟩ := hA.p
  obtain ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv, hwh⟩ := hpb.run
  let b : Region := (g 91, 24 * (g 90).toNat)
  have hb : eqSegBl g = [b] := rfl
  rw [hb, List.singleton_append] at hrun hpos hdisj
  have hbpos : 0 < b.2 := hpos b List.mem_cons_self
  refine At2.walk hp hA w1724 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- the capacity `0`: none, `eq`'s block being of positive size
    have h0 : g 90 = 0 := by
      have h := hc.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h
      exact h
    exfalso
    have : b.2 = 0 := by show 24 * (g 90).toNat = 0; rw [h0]; rfl
    omega
  let env := c1724.envAt k g st.data
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hs1 := hm.sameOutside_within hA.wf hww
  have hk1 := hm.kept_ro hA.wf
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0' (fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by norm_num⟩) hp
  have hk01 := hA.kept.trans hk1
  have hr1 := drop_rsp hAc hA hm r1
  have hpre := hrun1.rtPre he hr1
  have hdf1 : st1.data.df = false := hm.df.trans hpb.df
  have hbl := hrun1.blocks b List.mem_cons_self
  have hrdi : st1.data.regs.get64 .rdi = b.1 := hm.regs .rdi _ rdi
  have hlive : (reg st1.data .rdi, b.2) ∈ σc.live := by
    show (st1.data.regs.get64 .rdi, b.2) ∈ _
    rw [hrdi]; exact hbl.1
  obtain ⟨hbm, hbw, hb0, -⟩ := hpre.2.2.1.2.2 _ hlive
  refine (At2.call hA hm hpc (hfree σc b.2) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw, by
      show ∀ i < _, ¬scratchRet st1.data c.S (st1.data.regs.get64 .rdi + BitVec.ofNat 64 i)
      rw [hrdi]
      exact free_off he hr1 (b := b) fun p hp ↦ he.prov_off (hbl.2 p hp)⟩⟩, (by call_rule hdf1)⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOfT c env) e1727b fun st2 hq ↦ ?_).mono fun _ h ↦ ⟨_, h⟩
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0 hb0
  have hrd : reg st1.data .rdi = b.1 := hrdi
  rw [hrd] at hpost hl
  have hrun2 := hrun1.free he hr1 hpos hdisj hpost hl
  have hkeep : ∀ p, FrameP c p ∨ InRegions (a.taken ++ bl2058 g) p →
      st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    have hp' : FrameP c p ∨ InRegions (b :: (a.taken ++ bl2058 g)) p :=
      hp.imp id fun ⟨q, hq, h⟩ ↦ ⟨q, .tail _ hq, h⟩
    refine (hrun1.callKeep he hr1 hpost.2.2.2.1 hp' fun hin ↦ ?_).trans
      (keep_ret he hAc hA hm hww (fun q hq ↦ (hrun.blocks q hq).2) hp')
    rcases hp with hf | ⟨q, hq, hq'⟩
    · exact he.prov_off (hbl.2 p hin) (frameP_bytes he hf).1
    · have hne : b ≠ q := fun h ↦ by
        have := (List.pairwise_cons.mp hdisj).1 q hq
        rw [← h] at this
        exact not_apart_self hbpos this
      exact live_disj hrun1.frame.2.2.1 hbl.1 (hrun1.blocks q (.tail _ hq)).1 hne hin hq'
  have hkS : ∀ p, KeepS c a g p → st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    refine hkeep p ?_
    rcases hp with hp | hp | hp | hp
    · exact .inl (frameP_of (by norm_num) (by norm_num) hp)
    · exact .inl (frameP_of (by norm_num) (by norm_num) hp)
    · exact .inl (frameP_of (by norm_num) (by norm_num) hp)
    · exact .inr hp
  have hg' : gC [] [] [] env st2.data = g := rfl
  have hP : P1727 c pl g st2.data :=
    ⟨PEnd.step he hpb hdf2 (fun _ _ ↦ rfl) (bl' := fun _ ↦ []) ⟨haeq, haai, hmv, hwh⟩ hkS hrun2
      (fun q hq ↦ hpos q (.tail _ hq)) (List.pairwise_cons.mp hdisj).2, hVal⟩
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _ hbl.2,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e1727b_cov (H' := NoH _) (fun a h ↦ h) a
      h).elim .inl fun h ↦ .inr (.inl h), hP⟩
  rw [hBc.bounds, List.mem_singleton] at hq
  subst hq
  exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)

end

/-! ## The step -/

public section

variable [Host]

/-- **`S2Stmt`**: from `c1664`, the bound check (a stop past it), the product, `eq`'s drop, at
`c1727`. -/
theorem s2_step : S2Stmt := by
  intro k c pl g st hp he hfree hvs hA
  exact (s2_head hp he hA).bind fun _ ⟨_, h⟩ ↦
    (s2_val hp he hvs h).bind fun _ ⟨_, h⟩ ↦ s2_free hp he hfree h

end

#guard_axioms s2_step

end ProverX64V3Clmul.KeccakGkr.Prove
